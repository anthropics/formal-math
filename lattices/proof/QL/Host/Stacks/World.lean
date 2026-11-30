/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Host.Stacks.Spill
public import QL.Host.Stacks.Body
public import QL.Host.Stacks.Text
import QL.Host.Rounds.Trace
import QL.Num.Logs.Basic
import QL.Machine.Text.Respells

/-! # What the rounds of the machine with stacks are worth, and the program that carries them out -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree Alg Crypto Crypto.Comp ITree
open Machine (Rec deaf good_deaf length_silence)

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ} {w : ℕ} {v k : BinaryTree} {a : Act}

section
variable (O : FnT outerSig ω) (τ : ℝ≥0∞)

/-- The value of a call to the outside; nothing is claimed beyond an answer of the wrong length. -/
@[expose] noncomputable def called (q : Raw) (f : List Bool → ω → ℝ≥0∞) (μ : ω) : ℝ≥0∞ :=
  τ * (1 + 64 * q.2.1 + q.2.2.length : ℕ) + O (.inl q) (fun ws μ => ⨅ _ : ws.length = q.2.1, f (unpack ws) μ) μ

/-- The marking accounts for the words of a record. -/
@[expose] def Marks [Marking (ω → ℝ≥0∞)] : Prop :=
  ∀ (v : BinaryTree) f μ, O (.inr (pack v.prefixCode)) (fun _ => f) μ ≤ Marking.mark v f μ

end

section
variable (X : Outside Θ) (V : FnT (effSig Θ) ω)

/-- The same for the outside `X`. -/
noncomputable abbrev rawFn (τ : ℝ≥0∞) : Raw → (List Bool → ω → ℝ≥0∞) → ω → ℝ≥0∞ := called (X.worth V τ) τ

@[inherit_doc rawFn]
abbrev Keeps [Marking (ω → ℝ≥0∞)] : Prop := Marks (X.worth V 0)

theorem rawFn_eq (τ q f μ) : rawFn X V τ q f μ = ⨅ _ : X.ok q.1 q.2.2 q.2.1,
    τ * (1 + 64 * q.2.1 + q.2.2.length + X.time q.1 q.2.2 q.2.1 : ℕ) +
      val V (X.run q.1 q.2.2 q.2.1) (fun ws μ => ⨅ _ : ws.length = q.2.1, f (unpack ws) μ) μ := by
  simp only [called, Outside.worth, ENNReal.add_iInf, Nat.cast_add _ (X.time ..), mul_add, ← add_assoc]

end

variable {O : FnT outerSig ω} {τ : ℝ≥0∞} {cap n : ℕ} {Y : ℕ∞} {c : BinaryTree} {F : List Bool × St → ω → ℝ≥0∞} {σ : St}
  {μ : ω}

variable (τ w cap Y F) in
/-- The rounds as a valuation of the runs of the machine with stacks; nothing is said of records. -/
private noncomputable def inner (hO : O.Good ⊤) : World ω where
  T := rounds O τ w cap Y F
  τ := τ
  cap := cap
  width := w + 1
  height := Y
  marking := .forbid
  zero _ _ _ _ := rfl
  mono n _ _ _ _ := rounds_mono hO le_rfl n.le_succ
  step n v c k σ μ hc e d := by
    simpa [Act.cost, Act.value] using (rounds_succ (.step v k hc e) (Nat.cast_le.1 d) trivial).le
  note _ _ _ _ _ _ _ := le_top.trans_eq (add_top _).symm
  push n j s k σ μ hj hl d := by
    simpa [Act.cost, Act.value] using
      (rounds_succ (.push s k (Nat.le_of_lt_succ hj)) (Nat.cast_le.1 d) ⟨Nat.le_of_lt_succ hj, hl⟩).le
  pop n j k σ μ hj d := by
    simpa [Act.cost, Act.value] using
      (rounds_succ (.pop k (Nat.le_of_lt_succ hj)) (Nat.cast_le.1 d) (Nat.le_of_lt_succ hj)).le
  stamp _ _ _ _ _ _ _ := le_top.trans_eq (add_top _).symm

section
variable {marking : Marking (ω → ℝ≥0∞)}

private theorem stamps (hO : O.Good ⊤) (marks : Marks O) : (inner w τ cap Y F hO).Stamps marking where
  wide := w.succ_pos
  free := le_rfl
  opens n v k σ μ d := (rounds_succ (.note v k (by decide) (by decide)) (Nat.cast_le.1 d) trivial).trans_le
    (congrArg (· + _) ((congrArg _ Nat.cast_one).trans (mul_one τ))).le
  stamp n v k σ μ d := by
    refine (rounds_succ (.stamp k) (Nat.cast_le.1 d) ⟨σ, _, rfl⟩).trans_le ?_
    rw [Act.cost_stamp, Act.value_stamp, mul_comm]
    exact add_le_add_right (marks ..) _

variable (w τ cap Y F) in
/-- The same with records. -/
private noncomputable abbrev world (hO : O.Good ⊤) (marks : Marks O) : World ω :=
  (stamps (w := w) (τ := τ) (cap := 16 * cap) (Y := Y + cap) (F := F) hO marks).world le_rfl le_rfl

private theorem answers_world {G : Type} (hO : O.Good ⊤) (marks : Marks O)
    {E : FnT (rawSig G) ω} (le : ∀ g q f μ, called O τ q f μ ≤ E (g, q) f μ) :
    Answers (world w τ cap Y F hO marks) extC E 0 Y := by
  rintro ⟨g, b, m, q⟩ (_ | n) k σ μ r -
  · exact iSup_le fun _ => zero_le
  have small : dag (enc b ⫶ extC ⫶ k) ≤ 16 * cap := (Nat.cast_le.1 r.fits).trans (by omega)
  refine iSup_le fun low => ((rounds_succ (.ext b k) small ⟨σ, m, q, rfl⟩).trans_le ?_).trans (le g (b, m, q) ..)
  rw [Act.cost_ext, Act.value_ext]
  refine add_le_add_right (hO.mono_apply _ (fun ws _ μ => iInf_mono fun whole => ?_) μ) _
  exact le_iSup_of_le (le_trans (Nat.cast_le.2 (by simp [Raw.laid, SigBig.q, SigBig.a, whole]; omega)) low)
    (rounds_mono hO le_rfl n.le_succ)

/-- What a program with stacks is known to do bounds the value of the rounds. -/
theorem SimB.rounds_le {G β : Type} {ans : AllowedAnswers (rawSig G)} {st : Hid β → St} {t : Alg (rawSig G) (Hid β)}
    {K Z : ℕ} (h : SimB ans c nil σ w Y st t K Z) (hO : O.Good ⊤) (marks : Marks O)
    (low : (σ 0).length ≤ Y) {E : FnT (rawSig G) ω} (hE : E.Good ans)
    (le : ∀ g q f μ, called O τ q f μ ≤ E (g, q) f μ) (room : 2 * c.size + 40 + 16 * Z ≤ cap)
    {out : Hid β → List Bool × St} (fin : ∀ b, st b = (out b).2.put 0 ((out b).1.map some ++ [none])) (n μ) :
    rounds O τ w (16 * cap) (Y + cap) F n (extC ⫶ nil) (c ⫶ nil) σ μ ≤ K * τ +
      t.wp (E.price (K * τ)) (K * τ) (fun b μ => τ * (1 + (out b).1.length : ℕ) + F (out b) μ) μ := by
  have small : dag ((extC ⫶ nil) ⫶ c ⫶ nil) ≤ c.size + 20 := (dag_le_size _).trans (by simp [extC]; omega)
  have run := h ω (world w τ cap Y F hO marks) extC E 0 hE w.le_succ le_rfl
    (answers_world hO marks le) n nil μ ⟨Nat.cast_le.2 (by omega), le_top, nofun⟩
  refine ((le_iSup_of_le low le_rfl).trans run).trans
    (add_le_add_right (wp_mono_apply (hE.price _) (fun b _ μ => iSup_le fun _ => ?_) μ) _)
  obtain _ | n := n
  · exact zero_le
  refine (rounds_succ (.halt nil) ((dag_le_size _).trans (show _ ≤ 16 * cap by simp; omega)) ⟨_, _, fin b⟩).trans_le ?_
  rw [fin b, Act.cost_halt, Act.value_halt]; rfl

end

/-- Contents with local numbers of stacks, in the outermost frame. -/
@[expose] def St.placed (σ : St) : St := Frame.over ⟨[], 1, 2, St.empty, 0⟩ σ

theorem St.placed_put (σ : St) (l : List Sym) : (σ.put 1 l).placed = σ.placed.put 0 l :=
  ok_outermost.over_put (c := 1)

theorem placed_tab (l : List Sym) : (tab [[], l]).placed = St.empty.put 0 l := ok_outermost.over_call

/-- The stacks at the end: the output lies on the stack for calls. -/
abbrev _root_.Prod.leaves (b : List Bool × St) : St := b.2.put 1 (b.1.map some ++ [none])

variable (O) in
/-- The text `t`, whose calls go to the outside, is worth at most `B` if a round is worth `x` and an event `y`. -/
@[expose] def Spends [Marking (ω → ℝ≥0∞)] {G β : Type} (x y : ℝ≥0∞) (ans : AllowedAnswers (rawSig G))
    (t : Alg (rawSig G) β) (f : β → ω → ℝ≥0∞) (μ : ω) (B : ℝ≥0∞) : Prop :=
  ∃ E : FnT (rawSig G) ω, E.Good ans ∧ (∀ g q f μ, called O x q f μ ≤ E (g, q) f μ) ∧ t.wp (E.price y) y f μ ≤ B

/-- The small machine `c` carries out `t` on the stacks `σ` as they are, with `w` stacks, `16 cap` cells and `k` rounds
for an event. -/
@[expose] def Carries (c : BinaryTree) (w cap k : ℕ) (σ : St) {G : Type} (ans : AllowedAnswers (rawSig G))
    (t : Alg (rawSig G) (Hid (List Bool × St))) : Prop :=
  ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (O : FnT outerSig ω) (x y : ℝ≥0∞) F μ B, O.Good ⊤ → Marks O → k * x ≤ y →
    Spends O x y ans t (fun b μ => y * (1 + b.val.1.length : ℕ) + F (b.val.1, b.val.2.placed) μ) μ B →
    ∀ n, rounds O x w (16 * cap) ⊤ F n (extC ⫶ nil) (c ⫶ nil) σ.placed μ ≤ y + B

/-- One small machine carries out the texts. -/
theorem _root_.QL.InFrame.exists_carries {ι : Type} {sz : ι → ℕ} {σ : ι → St} {G : ι → Type} {ans}
    {t : ∀ i, Alg (rawSig (G i)) (Hid (List Bool × St))}
    (h : InFrame (bare sz) (fun _ => []) (fun _ => ⊤) σ ans (fun _ b => b.val.leaves) t) :
    ∃ᵈ (c : BinaryTree) (w : ℕ), ∃ k, PBd (bare sz) k ∧ ∀ i w' cap z, 2 + w ≤ w' → k i ≤ z →
      2 * c.size + 40 + 16 * z ≤ cap → Carries c w' cap z (σ i) (ans i) (t i) := by
  obtain ⟨w, A, -, used⟩ := h.use .refl (.frame_mk .nil (.const 1) (.const 2)) fun _ => ok_outermost
  obtain ⟨c, K, Z, hK, hZ, sim⟩ := used.sim
  refine ⟨c, w, _, (hK.add hZ).add (.const 1),
    fun i w' cap z wide small room ω _ O x y F μ B hO marks paid ⟨E, good, le, cost⟩ n => ?_⟩
  have once : x ≤ y := (le_mul_of_one_le_left' (Nat.one_le_cast.2 (by omega))).trans paid
  have run := SimB.rounds_le (((sim i).mono (show K i ≤ z by omega) (show Z i ≤ z by omega)).wide wide le_top)
    (τ := x) (F := F) hO marks le_top good le room (out := fun b => (b.val.1, b.val.2.placed))
    (fun b => St.placed_put ..) n μ
  rw [top_add] at run
  refine run.trans (add_le_add paid (le_trans ?_ cost))
  exact (wp_mono_apply (good.price _) (fun _ _ _ => by gcongr) μ).trans (wp_price_mono_apply good paid μ)

/-- What happens under `E` is accounted for by `E₀`, which sees the part `π` of the state. -/
@[expose] def Covers {S : Interface} {ω₀ : Type} (E₀ : FnT S ω₀) (E : FnT S ω) (π : ω → ω₀) : Prop :=
  ∀ q g f f' μ (c : ℕ), E₀ q g (π μ) ≤ c → (∀ a ν, g a (π ν) ≤ c → f' a ν ≤ f a ν) → E q f' μ ≤ E q f μ

section
variable {ω₀ : Type} {V : FnT (effSig Θ) ω} {V₀ : FnT (effSig Θ) ω₀} {π : ω → ω₀}

theorem covers_worst (hV : V.Good ⊤) : Covers (worst Θ) V fun _ => () := fun q g _ _ μ _ le h =>
  hV.mono_apply q (fun a _ ν => h a ν ((le_iSup (g · ()) a).trans le)) μ

theorem Covers.val_le {α : Type} {t : Comp Θ α} (h : Covers V₀ V π) {g : α → ω₀ → ℝ≥0∞}
    {f f' : α → ω → ℝ≥0∞} {c : ℕ} {μ} (le : val V₀ t g (π μ) ≤ c) (hf : ∀ a ν, g a (π ν) ≤ c → f' a ν ≤ f a ν) :
    val V t f' μ ≤ val V t f μ := by
  induction t generalizing μ with
  | done a => exact hf a μ le
  | ask e q k ih => exact h _ _ _ _ μ c le fun r _ => ih r

private theorem Covers.worth (h : Covers V₀ V π) (X : Outside Θ) (time τ₀) :
    Covers (X.worth V₀ τ₀) ({ X with time }.worth V τ) π
  | .inl _, _, _, _, _, _, le, hf =>
    iInf_mono fun ok => add_le_add_right (h.val_le (le_add_self.trans ((iInf_pos ok).ge.trans le)) hf) _
  | .inr _, _, _, _, _, _, le, hf => h.val_le le hf

/-- An action adds at most one symbol to a stack. -/
private theorem Covers.value_le {O₀ : FnT outerSig ω₀} (h : Covers O₀ O π) (ok : a.Ok σ w Y) {G₀ G G'} {c : ℕ}
    (le : a.value O₀ σ G₀ (π μ) ≤ c) (done : ∀ o ν, G' (.inr o) ν ≤ G (.inr o) ν) (more : ∀ p ν,
      (∀ j, (p.1 j).length ≤ (σ j).length + 1) → G₀ (.inl p) (π ν) ≤ c → G' (.inl p) ν ≤ G (.inl p) ν) :
    a.value O σ G' μ ≤ a.value O σ G μ := by
  cases a with
  | ext =>
    obtain ⟨σ, m, q, rfl⟩ := ok
    simp only [Act.value_ext] at le ⊢
    refine h _ _ _ _ μ c le fun ws ν le => iInf_mono fun whole => more _ ν (fun j => ?_) ((iInf_pos whole).ge.trans le)
    simp only [St.put_apply]
    split <;> simp [Raw.laid, whole]; omega
  | stamp =>
    obtain ⟨σ, q, rfl⟩ := ok
    simp only [Act.value_stamp] at le ⊢
    refine h _ _ _ _ μ c le fun _ ν => more _ ν fun j => ?_
    simp only [St.put_apply]
    split <;> simp
    omega
  | halt => exact done ..
  | stay => exact more _ μ (fun _ => Nat.le_succ _) le
  | push => exact more _ μ (fun j => by simp only [St.put_apply]; split <;> simp [*]) le
  | pop => exact more _ μ (fun j => by simp only [St.pop_apply]; split <;> simp [*]; omega) le

/-- If the rounds cost at most `B` under `O₀`, no stack is higher than `B + 1`. -/
private theorem rounds_cut {O₀ : FnT outerSig ω₀} (covers : Covers O₀ O π) {B h : ℕ} {F₀}
    (low : ∀ j, (σ j).length ≤ h + 1) (hB : h + rounds O₀ 1 w cap Y F₀ n v k σ (π μ) ≤ B) :
    rounds O τ w cap (B + 1 : ℕ) F n v k σ μ ≤ rounds O τ w cap Y F n v k σ μ := by
  induction n generalizing v k σ μ h with
  | zero => rfl
  | succ n ih =>
    refine le_iInf fun ⟨d, a, nx, does, ok⟩ => ?_
    have pos := a.cost_pos σ
    rw [rounds_succ does d ok, one_mul, ← add_assoc, ← Nat.cast_add] at hB
    obtain ⟨left, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (le_self_add.trans hB))
    rw [Nat.cast_add _ left, ENNReal.add_le_add_iff_left (by simp)] at hB
    have ok' : a.Ok σ w (h + a.cost σ + left + 1 : ℕ) := by
      cases a <;> try exact ok
      exact ⟨ok.1, Nat.cast_lt.2 ((low _).trans_lt (by omega))⟩
    rw [rounds_succ does d ok', does.plan_eq]
    refine add_le_add_right (covers.value_le ok hB (fun _ _ => ?_) fun p ν grown rest => ?_) _
    exacts [le_rfl, ih (h := h + a.cost σ) (fun j => (grown j).trans (by have := low j; omega))
      ((add_le_add_right rest _).trans_eq (Nat.cast_add ..).symm)]

end

section
variable {d : Dims} {xc : Ext Ω Ξ} {rc} {Sx N ρ : ℕ} {V : FnT (effSig Θ) ω} {B : ℝ≥0∞} {r : ℕ} {g M M' : ℕ∞}
  (fit : d.Suits Sx) (hx : Serves xc rc V τ O Sx d.E N) (hV : V.Good ⊤) (large : 5000 ≤ r)
  (hN : r * (1 + d.Y) + 30 * N ≤ d.N)
include fit hx hV large hN

/-- Words arrive by `c₁`, the rounds are run from the start of the small machine, and `c₂` follows. -/
theorem value_phase {p C post} {c₁ c₂ : Asm.Code Ω Ξ} {m y e : ℕ} (hρ : roundCost d.w c cap + 2 * e ≤ ρ)
    (room : d.Roomy r g M') (space : guestSpace d.w c cap + M' ≤ M) (tame : Tame (21 + d.w) c₁) (low : y ≤ g)
    (few : m ≤ d.N) (enter : ∀ y', y ≤ y' → (d.tall r y').zone.Exec Θ c₁ C (m * d.unit) ((d.tall r y').Stores σ))
    (halted : ∀ (y : ℕ) o σ s E μ, y ≤ g → (d.tall r y).Rep s E → Dims.Halted o σ s →
      c₂.Value (d.growing r g p M) V τ 0 E post μ (τ * (e * ((pack o).length + 1) : ℕ) + F (o, σ) μ))
    (hB : ∀ n, τ * (m * d.unit : ℕ) + rounds O (τ * ρ) d.w cap (d.Y + g) F n (extC ⫶ nil) (c ⫶ nil) σ μ ≤ B) :
    (c₁.seq ((runC d.w c xc rc).seq c₂)).Value (d.growing r g p M) V τ 0 C post μ B := by
  refine .seq_least (Dims.climb low fun y' le low => (Zone.Exec.value (y := fun ν => ⨅ _ : ν = μ, ⨆ n,
    rounds O (τ * ρ) d.w cap (d.Y + g) F n (extC ⫶ nil) (c ⫶ nil) σ μ) ((enter y' le).mono
      (fun _ C stores ν => le_iInf ?_) le_rfl) hV Dims.admits tame (Nat.mul_le_mul_right _ (le_add_right few))).le ?_)
  · rintro rfl
    exact Asm.Code.Value.least_le (.seq_least (value_runC fit hx hV large hN low hρ room space stores
      (fun y o σ s E μ low r h => (halted y o σ s E μ low r h).least_le) (le_iSup (rounds _ _ _ _ _ _ · _ _ _ _))))
  · rw [iInf_pos rfl, ENNReal.add_iSup]
    exact iSup_le hB

omit fit hx in
/-- The output is sunk to the address zero. -/
theorem value_finishC {F : List Bool → ω → ℝ≥0∞} {p o s E} {y e : ℕ} (he : 10 ≤ e) (low : y ≤ g)
    (rep : (d.tall r y).Rep s E) (halted : Dims.Halted o σ s) : finishC.Value (d.growing r g p M) V τ 0 E
      (shownBy F) μ (τ * (e * ((pack o).length + 1) : ℕ) + F o μ) := Dims.climb low fun y' le _ => by
  have words : s.out.length ≤ 2 * (d.Y + y') + 1 := (rep.taller le).short
  have ten := d.ten_le
  have few : 5000 * (1 + d.Y) + 5000 * y' ≤ d.N + r * y' :=
    add_le_add (le_trans (by gcongr) (le_of_add_le_left hN)) (by gcongr)
  refine (Zone.Exec.value (y := F o) ((rep.taller le).finish.mono
    (fun _ E ended μ => iInf₂_le o (halted.out ▸ ended.lies).shows) le_rfl) hV Dims.admits tame_short
    (le_trans (by omega) (Nat.mul_le_mul few ten))).le ?_
  exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (by rw [halted.out]; nlinarith)) τ) _

omit fit hx hV large hN in
/-- A part of what is paid first is paid before. -/
theorem exists_between {a c e : ℝ≥0∞} {f : ℕ → ℝ≥0∞} (h : ∀ n, a + f n ≤ B) (le : c + e ≤ a) :
    ∃ B', (∀ n, e + f n ≤ B') ∧ c + B' ≤ B :=
  ⟨_, le_iSup _, (ENNReal.add_iSup _).trans_le (iSup_le fun n => by grw [← add_assoc, le, h n])⟩

omit fit hx hV large hN in
theorem start_paid (dear : 5000 * d.unit ≤ ρ) : τ * (65 : ℕ) +
    τ * (501 * (1 + 64 * d.input.length + d.L) * d.unit : ℕ) ≤ τ * ρ * (1 + 64 * d.input.length + d.L : ℕ) := by
  rw [← mul_add, ← Nat.cast_add, mul_assoc τ, ← Nat.cast_mul]
  refine mul_le_mul_right (Nat.cast_le.2 (le_trans ?_ (Nat.mul_le_mul_right _ dear))) τ
  nlinarith [Nat.mul_le_mul d.ten_le (le_add_right le_self_add : 1 ≤ 1 + 64 * d.input.length + d.L)]

/-- The program. -/
theorem goes_hostProgram {F : List Bool → ω → ℝ≥0∞} (hr : Tame 20 rc) (hρ : roundCost d.w c cap + 20 ≤ ρ)
    (room : d.Roomy r g M') (space : guestSpace d.w c cap + M' ≤ M) (told : d.told = d.L)
    (hB : ∀ n, τ * ρ * (1 + 64 * d.input.length + d.L : ℕ) + rounds O (τ * ρ) d.w cap (d.Y + g) (F ·.1) n (extC ⫶ nil)
      (c ⫶ nil) (firstSt d.input d.L) μ ≤ B)
    (reads : Lies (Prog.memOf d.whole) 0 d.input := by exact lies_memOf _) :
    Goes V τ (shownBy F) M 0 (hostProgram d.w c xc rc) (.start [d.input.length, d.L] d.whole) μ B := by
  have short : 1 + 64 * d.input.length + d.L ≤ 1 + d.Y := by have := fit.input; omega
  have few : 5000 * (1 + d.Y) ≤ d.N := le_trans (by gcongr) (le_of_add_le_left hN)
  obtain ⟨B', hB', le⟩ := exists_between hB (start_paid
    ((Nat.mul_le_mul_right _ (by decide)).trans (le_roundCost.trans (le_of_add_le_left hρ))))
  have start y : (d.tall r y).zone.Exec Θ (startC d.w) d.first (501 * (1 + 64 * d.input.length + d.L) * d.unit) _ :=
    (Dims.run_startC (fit.tall r y) told reads :)
  rw [hostProgram, ← show d.first = .start [d.input.length, d.L] d.whole by rw [Dims.first, told]]
  exact (Dims.goes_assemble hV (tame_startC.seq ((tame_runC hx.tame hr).seq tame_short)) (by omega)
    (fun y low => (room y low).trans (le_add_self.trans space))
    (value_phase (F := (F ·.1)) (e := 10) fit hx hV large hN hρ room space tame_startC zero_le (by omega)
      (fun y _ => start y) (fun _ _ _ _ _ _ low rep halted => value_finishC hV large hN le_rfl low rep halted) hB')
    fun _ _ => le_rfl).mono le

end

/-! ## The program of the trusted machine for an algorithm on long data, under any valuation -/

/-- What determines a program: the code and the number of stacks. -/
structure Source : Type where
  code : BinaryTree
  width : ℕ

/-- The program that sends its records to the recorder, with the code `xc` for calls to the outside, which may call the
recorder too. -/
@[expose] def Source.voiced (s : Source) (xc : Ext (Adjoin Ω)) : Prog (Adjoin Ω) Empty :=
  hostProgram s.width s.code xc recordC

/-- The same if the outside does not call the recorder. -/
@[expose] def Source.loud (s : Source) (xc : Ext Ω) : Prog (Adjoin Ω) Empty := s.voiced xc.loud

theorem Source.withheld_voiced (s : Source) {xc : Ext (Adjoin Ω)} {o} (hx : ∀ b, (xc b).Avoids False (· = o)) :
    Withheld o (s.voiced xc) := withheld_hostProgram hx id

instance {s : Source} {xc : Ext Ω} : Withheld none (s.loud xc) :=
  s.withheld_voiced fun b => .mapNames _ _ ((xc b).avoids_bot.mono id nofun)

/-- The program. -/
@[expose] def Source.prog (s : Source) (xc : Ext Ω) : Prog Ω Empty := silence (s.loud xc)

theorem Source.classical_voiced (s : Source) {xc : Ext (Adjoin Ω)} (hx : ∀ b, (xc b).Classical) :
    (s.voiced xc).Classical := classical_hostProgram hx id

theorem Source.classical_loud (s : Source) {xc : Ext Ω} (hx : ∀ b, (xc b).Classical) : (s.loud xc).Classical :=
  s.classical_voiced fun b => (hx b).mapNames ..

theorem Source.classical_prog (s : Source) {xc : Ext Ω} (hx : ∀ b, (xc b).Classical) : (s.prog xc).Classical :=
  classical_silence.2 (s.classical_loud hx)

theorem Source.length_voiced (s : Source) {xc : Ext (Adjoin Ω)} (tame : ∀ b, Tame 20 (xc b)) {a : ℕ}
    (short : (xc false).length + (xc true).length ≤ 500 + a) :
    (s.voiced xc).length ≤ bodyConst s.width s.code + 10 + a := by
  have := length_hostProgram (w := s.width) (c := s.code) (rc := recordC) tame (.of_check rfl) le_rfl
  rw [voiced]; omega

theorem Source.length_prog (s : Source) {xc : Ext Ω} (tame : ∀ b, Tame 20 (xc b)) {a : ℕ}
    (short : (xc false).length + (xc true).length ≤ 500 + a) :
    (s.prog xc).length ≤ bodyConst s.width s.code + 10 + a := by
  have same b : (xc.loud b).length = (xc b).length := Asm.Code.length_mapNames ..
  rw [prog, length_silence]
  exact s.length_voiced (xc := xc.loud) (fun b => (tame b).mapNames some) (by rwa [same, same])

section
variable {S : Interface} [SigBig S] {G β : Type} (O : FnT outerSig ω) (X : Outside Θ) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞)
  (ans : AllowedAnswers S) (t : Alg S β) (h : ∀ q, Alg (rawSig G) (S.Answer q))
  (rans : AllowedAnswers (rawSig G)) (a : ℕ) (E : FnT S ω)

/-- The calls of `t`, answered by `h` through an outside that is worth `O`, are worth at most `E`, but for work that is
linear in the query. -/
structure Repays [Marking (ω → ℝ≥0∞)] : Prop where
  good : E.Good ans
  raw : ∃ E' : FnT (rawSig G) ω, E'.Good rans ∧ (∀ g q f μ, called O τ q f μ ≤ E' (g, q) f μ) ∧
    ∀ x, τ ≤ x → ∀ q, t.Asked ans q →
    ∀ f μ, (h q).wp (E'.price x) x f μ ≤ (a * ((SigBig.q q).length + 1) : ℕ) * x + E q f μ

/-- The same for the outside `X`. -/
abbrev Worth [Marking (ω → ℝ≥0∞)] : Prop := Repays (X.worth V τ) τ ans t h rans a E

/-- At most `N` events, the time of the calls included. -/
@[expose] def Within (N : ℕ) : Prop :=
  ∃ E, Worth X (worst Θ) 1 ans t h rans a E ∧ ∀ y : ℕ, 1 ≤ y → t.wp (E.price y) y 0 () ≤ y * N

/-- At most `N` events, records included, in the runs that occur under `O` from the state `μ`. -/
@[expose] def Lasts (μ : ω) (N : ℕ) : Prop :=
  ∃ (ω₀ : Type) (_ : Marking (ω₀ → ℝ≥0∞)) (O₀ : FnT outerSig ω₀) (π : ω → ω₀) (E₀ : FnT S ω₀),
    O₀.Good ⊤ ∧ Covers O₀ O π ∧ Marks O₀ ∧ Repays O₀ 1 ans t h rans a E₀ ∧ ∀ y : ℕ, 1 ≤ y →
        t.wp (E₀.price y) y 0 (π μ) ≤ y * N

/-- The same for the outside `X`, the time of the calls included. -/
@[expose] def WithinKept (μ : ω) (N : ℕ) : Prop :=
  ∃ (ω₀ : Type) (_ : Marking (ω₀ → ℝ≥0∞)) (V₀ : FnT (effSig Θ) ω₀) (π : ω → ω₀) (E₀ : FnT S ω₀),
    V₀.Good ⊤ ∧ Covers V₀ V π ∧ Keeps X V₀ ∧ Worth X V₀ 1 ans t h rans a E₀ ∧ ∀ y : ℕ, 1 ≤ y →
        t.wp (E₀.price y) y 0 (π μ) ≤ y * N

variable {O X V τ ans t h rans a E}

theorem WithinKept.lasts {μ N time} (within : WithinKept X V ans t h rans a μ N) :
    Lasts ({ X with time }.worth V τ) ans t h rans a μ N :=
  have ⟨ω₀, m, _, π, E₀, good, covers, keeps, rest⟩ := within
  ⟨ω₀, m, _, π, E₀, Outside.good_worth _ good 1, covers.worth X _ 1, fun v => keeps v, rest⟩

section
variable {ar : Arity Ω Empty} {X : Outside ar.qsig} {V : FnT (effSig ar.qsig) ω} {N : ℕ}

theorem keeps_deaf : Keeps X.loud (deaf V) := fun _ _ μ => (congrFun (val_deaf_each ..) μ).le

theorem Worth.loud (h' : Worth X V τ ans t h rans a E) : Worth X.loud (deaf V) τ ans t h rans a E :=
  have ⟨E', good, le, calls⟩ := h'.raw
  ⟨h'.good, E', good, fun g q f μ =>
      le_trans (by simp only [called, Outside.worth, Outside.loud, val_deaf_heard, le_refl]) (le g q f μ),
    calls⟩

theorem Within.loud (within : Within X ans t h rans a N) {V : FnT (effSig (Rec ar)) ω} (hV : V.Good ⊤) (μ) :
    WithinKept X.loud V ans t h rans a μ N := by
  obtain ⟨E, worth, events⟩ := within
  refine ⟨_, .unseen, deaf (worst _), fun _ => (), E, good_deaf good_worst, fun q g f f' μ c le h => ?_, keeps_deaf,
      worth.loud,
    events⟩
  refine covers_worst hV q g f f' μ c (le_trans ?_ le) h
  obtain ⟨(_ | _) | _ | _ | _ | _ | _ | _ | _, q⟩ := q
  case call.none => exact iSup_le fun r : BitVec 0 => by rw [Subsingleton.elim r 0]; rfl
  case abort => exact iSup_le nofun
  all_goals rfl

end

variable [Enc β]

private theorem wp_whole {_ : Marking (ω → ℝ≥0∞)} {E' : FnT (rawSig G) ω} (hE : E.Good ans) {x : ℝ≥0∞}
    (le : ∀ q, t.Asked ans q →
      ∀ f μ, (h q).wp (E'.price x) x f μ ≤ (a * ((SigBig.q q).length + 1) : ℕ) * x + E q f μ) {K n : ℕ}
      (pays : t.Pays ans K leafCount)
    {g : Hid β → ω → ℝ≥0∞} {f : β → ω → ℝ≥0∞}
    (hg : ∀ b, t.Out ans b → ∀ μ, g ⟨b⟩ μ ≤ (2 * leafCount b + 1 : ℕ) * x + f b μ) (μ) :
    (whole n t h).wp (E'.price x) x g μ ≤ (n + 1 + (K + 1) * (a + 12) : ℕ) * x +
      t.wp (E.price (((K + 1) * (a + 12) : ℕ) * x)) (((K + 1) * (a + 12) : ℕ) * x) f μ := by
  have e : ((a + 12 : ℕ) * x + K * ((a + 12 : ℕ) * x) : ℝ≥0∞) = ((K + 1) * (a + 12) : ℕ) * x := by push_cast; ring
  have := pays ω inferInstance E ((a + 12 : ℕ) * x) ((a + 12 : ℕ) * x) f μ hE
  rw [e] at this
  rw [whole, wp_after_apply, wp_bind, Alg.answer, wp_subst, wp_bind, Alg.inr, wp_subst, Nat.cast_add (n + 1),
    add_mul ((n + 1 : ℕ) : ℝ≥0∞), add_assoc ((n + 1 : ℕ) * x), Nat.cast_succ n]
  refine add_le_add_right (le_trans ?_ ((add_le_add_right this ((a + 12 : ℕ) * x)).trans_eq (by rw [← add_assoc, e]))) _
  refine wp_le_apply (hE.byLength ((a + 12 : ℕ) * x) ((a + 12 : ℕ) * x))
    (le_mul_of_one_le_left' (by exact_mod_cast Nat.le_add_left 1 (a + 11))) (fun q o f μ => ?_) (fun b o μ => ?_) μ
  · simp only [wp_ask, wp_bind, wp_tick_apply, FnT.byLength]
    refine (add_le_add_right (le q o f μ) x).trans ?_
    rw [← add_assoc, ← mul_assoc, ← add_mul, ← one_add_mul]
    exact add_le_add_left (mul_le_mul_left (by norm_cast; nlinarith) _) _
  · simp only [wp_pure, wp_charge_apply]
    refine (add_le_add_right (hg b o μ) _).trans ?_
    rw [← add_assoc, ← add_assoc, ← mul_assoc, ← add_mul, ← add_mul]
    exact add_le_add_left (mul_le_mul_left (by norm_cast; nlinarith) _) _

end

/-- What precedes the first event is linear in the length `n` of the input. -/
private theorem start_le {z n κ R Q : ℕ} (hz : z ≤ n) (hκ : κ ≤ n) (hQ : 1 ≤ Q) :
    1 + 64 * κ + (R + 1) + (200 * z + 1 + Q) * (R + 1) ≤ 300 * Q * (R + 1) * (n + 1) := by logs

end QL.Tape

namespace QL

open QL.BinaryTree Alg Tape Crypto

/-- One code; the value of its rounds on stacks whose height is linear in `R` and the input. -/
theorem Big.exists_rounds {ι : Type} {sz : ι → ℕ} {x : ι → BinaryTree} {M : ι → ℕ∞} {S : ι → Interface}
    [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {β : ι → Type} [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (β i)} {G : ι → Type} {rans : ∀ i, AllowedAnswers (rawSig (G i))}
    {h : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)} {a : ι → ℕ} (ht : Big (bare sz) (fun i => [x i]) M ans t)
    (ha : PBd (bare sz) a) (hh : Server (bare sz) (fun i => (t i).Asked (ans i)) rans h)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (rans i) (ans i q)) :
    ∃ᵈ (c : BinaryTree) (w : ℕ), ∃ cap J, PBd (bare sz) cap ∧ PBd (bare sz) J ∧
      ∀ i (R : ℕ) (Y : ℕ∞), (J i * (R + (x i).prefixCode.length + 1) + 1 : ℕ) ≤ Y →
      ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (O : FnT outerSig ω) τ E f (F : List Bool → ω → ℝ≥0∞) μ, O.Good ⊤ →
        Marks O → M i ≤ R ∨ Lasts O (ans i) (t i) (h i) (rans i) (a i) μ R →
          Repays O τ (ans i) (t i) (h i) (rans i) (a i) E → (∀ b μ, F (true :: (enc b).prefixCode) μ ≤ f b μ) →
          ∀ k, τ * (1 + 64 * (pack (x i).prefixCode).length : ℕ) + rounds O τ w (cap i) Y (F ·.1) k
            (extC ⫶ nil) (c ⫶ nil) (firstSt (pack (x i).prefixCode) 0) μ ≤
          J i * τ * ((x i).prefixCode.length + 1) + (t i).wp (E.price (J i * τ)) (J i * τ) f μ := by
  obtain ⟨c, w, -, R₀, Z, hR₀, hZ, sim⟩ := ht.exists_whole hh sure
  obtain ⟨P, hP, pays⟩ := ht.pays
  let cap i := 2 * c.size + 40 + 16 * Z i
  let J i := 300 * ((P i + 1) * (a i + 12)) * (R₀ i + 1) + cap i
  have hcap : PBd (bare sz) cap := (PBd.const (2 * c.size + 40)).add ((PBd.const 16).mul hZ)
  refine ⟨c, w, _, J, (PBd.const 16).mul hcap,
    (((PBd.const 300).mul ((hP.add (.const 1)).mul (ha.add (.const 12)))).mul (hR₀.add (.const 1))).add hcap,
    fun i R Y hY => ?_⟩
  obtain ⟨st, sim, fin⟩ := sim i
  choose below fin using fin
  let first := (firstSt (pack (x i).prefixCode) 0 0).length
  have short : first ≤ (x i).prefixCode.length + 65 := by simp [first, firstSt, length_pack]; omega
  have len := length_prefixCode (x i)
  have words : (pack (x i).prefixCode).length ≤ (x i).prefixCode.length := by rw [length_pack]; omega
  have pos : 1 ≤ (P i + 1) * (a i + 12) := Nat.mul_pos (by omega) (by omega)
  have start : _ ≤ J i * _ :=
    (start_le (R := R₀ i) (show (x i).size ≤ (x i).prefixCode.length by omega) words pos).trans
      (Nat.mul_le_mul_right _ le_self_add)
  have event : (P i + 1) * (a i + 12) * (R₀ i + 1) ≤ J i := le_add_right (Nat.mul_le_mul (by omega) (by omega))
  have high : 300 * (R₀ i + 1) + cap i ≤ J i := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have main {ω} [Marking (ω → ℝ≥0∞)] {O : FnT outerSig ω} {τ E f μ} {F : List Bool → ω → ℝ≥0∞}
      (hO : O.Good ⊤) (marks : Marks O) (W : Repays O τ (ans i) (t i) (h i) (rans i) (a i) E)
      (hF : ∀ b μ, F (true :: (enc b).prefixCode) μ ≤ f b μ) (k) :
      τ * (1 + 64 * (pack (x i).prefixCode).length : ℕ) + rounds O τ w (16 * cap i)
        (R₀ i * (M i + (x i).size + 1) + first + cap i) (F ·.1) k (extC ⫶ nil) (c ⫶ nil)
        (firstSt (pack (x i).prefixCode) 0) μ ≤
        J i * τ * ((x i).prefixCode.length + 1) + (t i).wp (E.price (J i * τ)) (J i * τ) f μ := by
    obtain ⟨good, E', good', le, le'⟩ := W
    have lo : τ ≤ (R₀ i + 1 : ℕ) * τ := le_mul_of_one_le_left' (by exact_mod_cast Nat.le_add_left ..)
    have out (b : β i) :
        τ * (1 + (true :: (enc b).prefixCode).length : ℕ) ≤ (2 * leafCount b + 1 : ℕ) * ((R₀ i + 1 : ℕ) * τ) := by
      rw [List.length_cons, length_prefixCode, mul_comm, add_comm 1]; gcongr
    grw [Tape.SimB.rounds_le ((sim.mono (Nat.le_succ _) le_rfl).wide le_rfl le_self_add) hO marks le_add_self good' le
        le_rfl (out := fun b => (_, below b)) fin k μ,
      wp_whole good (le' _ lo) (pays i) (f := f) (fun b _ μ => add_le_add (out b) (hF b μ)) μ, ← add_assoc,
      ← add_assoc]
    refine add_le_add ?_ (wp_price_mono_apply good (by rw [← mul_assoc]; gcongr; exact_mod_cast event) μ)
    rw [mul_comm τ, ← mul_assoc, ← add_mul, ← add_mul, mul_right_comm]
    gcongr; exact_mod_cast start
  intro ω _ O τ E f F μ hO marks mem W hF k
  obtain hM | ⟨_, _, O₀, π, E₀, hO₀, covers, marks₀, W₀, events⟩ := mem
  · refine (add_le_add_right (rounds_mono hO (le_trans ?_ hY) le_rfl) _).trans (main hO marks W hF k)
    calc _ ≤ (R₀ i : ℕ∞) * (R + (x i).size + 1) + first + cap i := by gcongr
      _ ≤ _ := by
        have := Nat.mul_le_mul_right (R + (x i).prefixCode.length + 1) high
        have : R₀ i * (R + (x i).size + 1) ≤ R₀ i * (R + (x i).prefixCode.length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        clear_value first cap J
        norm_cast
        nlinarith
  · refine (add_le_add_right ((rounds_mono hO hY le_rfl).trans (rounds_cut (F₀ := 0) covers
      (h := 1 + 64 * (pack (x i).prefixCode).length) (fun j => ?_) ?_)) _).trans (main hO marks W hF k)
    · simp only [firstSt, St.put_apply]
      split <;> simp
    refine ((congrArg (· + _) (one_mul _)).ge.trans
        (main hO₀ marks₀ W₀ (F := 0) (f := 0) (fun _ _ => le_rfl) k)).trans ?_
    rw [mul_one]
    exact (add_le_add_right (events (J i) (by omega)) _).trans_eq (by push_cast; ring)

end QL
