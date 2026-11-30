/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Typed
public import QL.Quantum.Long.Closings.Written
import QL.Num.Logs.Basic
import QL.Close.Format.Marks

/-! # An algorithm with long circuits, then a classical computation that takes long

The second part is the only round of a chain; it runs no circuit and takes no qubits. -/

public section

namespace QL

theorem Ctx.allow_le {Γ : Ctx} {Q : Γ.ι → ℕ} : (Γ.allow Q).Le Γ id :=
  ⟨.inp, Ctx.Bounds.refl.older⟩

namespace Long

open Alg Machine Program
open Crypto (Prog Word)

/-! ## A round without circuits -/

section
variable {s : Source₂} (quiet : s.quiet = true)
include quiet

private theorem turn_quiet (Λ l) : s.turn Λ l = idleNoting.den (hosted s.round) Λ (Prog.memOf l) := by
  rw [Source₂.turn, quiet]
  rfl

private theorem qubitsWithin_quiet (Λ q : ℕ) (l) : (s.turn Λ l).QubitsWithin q 0 := by
  rw [turn_quiet quiet]
  exact (Device.qubitsWithin_den (D := idleNoting) q.zero_le _).mono (by simp)

variable {α : Type} {u : Alg noInterface α} {out : α → List Bool} {a b j L K E : ℕ} {l : List Word}
  (stage : Stage s.round a b j L) (sim : Sim ⊤ s.round (start L l) (u.bind fun y => .pure (out y)) K)
  (events : u.events (.on ⊤) ≤ E) (rounds : 6 + K + (K + 1) * E < 2 ^ j)
include stage sim events rounds

/-- It returns what the text returns. -/
private theorem averages_quiet {y : α} (sure : u.Sure ⊤ (· = y)) :
    Averages (s.turn (packed a b j L) l) (.pure y) out := fun f => by
  obtain ⟨-, -, result, words⟩ := stage.eval
  have run := sim.loose (l := out y) events (sure.bind fun _ e => .pure (e ▸ rfl))
  have code := stage.code
  have ends := Device.mute_den (D := idleDevice) (echo := false) (μ := Prog.memOf l) (l := l) (by omega)
    (fun _ _ => rfl) (words.symm ▸ rounds_of_loose (run.mono (by omega)))
  exact turn_quiet quiet .. ▸ ends ▸ .done _ f

/-- It shows the execution of the text. -/
private theorem reveals_quiet (B) : Reveals (s.turn (packed a b j L) l) (u.subst fun q : Empty => q.elim) out B := by
  obtain ⟨-, -, result, words⟩ := stage.eval
  have code := stage.code
  rw [turn_quiet quiet]
  refine (View.matches_den (D := idleDevice) (V := idleView) (w := 0) (input := l) shownBy_idleView (by omega)
    fun _ _ => rfl).mono ?_
  rw [words]
  rintro l _ ⟨_ | o, run, rfl⟩
  · exact (sim.completes (by omega) (fun q : Empty => q.elim) events (by omega) run).elim
  · obtain ⟨_, rfl, -, shown⟩ := sim.shows (closed_withCalls nofun) (by omega) (fun q : Empty => q.elim) run
    obtain ⟨y, text, rfl⟩ := shown_map.1 shown
    exact ⟨y, Behavior.to_loose (text.subst rfl fun q : Empty => q.elim), congrArg (outWords _) (enc_bits _)⟩

end

/-- One code for rounds whose time is polynomial in `Q` too; the exponent of the level is linear in the digits of
`Q`. -/
private theorem exists_quiet {Γ : Ctx} {Q u w : Γ.ι → ℕ} {σ : Γ.ι → Type} [∀ i, Enc (σ i)] {I : ∀ i, σ i → Prop}
    {step : ∀ i, σ i → Alg noInterface (σ i × Option (List Bool))}
    (hs : Brisk (states (Γ.allow Q) I) (fun _ => ⊤) fun p => step p.1 p.2.1) (hu : PBd Γ u) (hw : PBd Γ w)
    (fit : ∀ i s, I i s → leafCount s ≤ u i) :
    ∃ᵈ (c : BinaryTree) (e : ℕ × ℕ × ℕ), ∀ i j, j = linExp e (Q i).size (Γ.sz i).size →
      Stage c (actExp 0 0 j) (cellExp 0 j) j (u i) ∧ u i + 1 + w i < 2 ^ j ∧ ∃ K E : ℕ, 6 + K + (K + 1) * E < 2 ^ j ∧
        ∀ s, I i s → Sim ⊤ c (resume (u i) s) ((step i s).bind fun o => .pure (spell (u i) o)) K ∧
          (step i s).events (.on ⊤) ≤ E := by
  obtain ⟨_, hE, events⟩ := hs.events
  obtain ⟨E, hE, le⟩ := hE.of_pull
  obtain ⟨c, K, hK, sim⟩ := exists_turn hs.feas (hu.allow Q) fit
  have size : (Ctx.two Γ.ι Γ.inp (fun i => 2 ^ (Q i).size) fun i => 2 ^ (Γ.sz i).size).Le Γ id :=
    .of_sz (by exact .inp) (PBd.two_of_two.of_le fun _ => (Nat.lt_size_self _).le)
  have two := size.allow Q (PBd.one_of_two.of_le fun _ => (Nat.lt_size_self _).le)
  obtain ⟨e, big⟩ := exists_lt_two_pow ((((((PBd.const 6).add hK).add ((hK.add (.const 1)).mul hE)).max
    (((hu.add (.const 1)).add hw).allow Q)).max (.const (3 * textSize (hosted c) + 5))).le two)
  simp only [max_lt_iff, id] at big
  refine ⟨c, e, ?_⟩
  rintro i _ rfl
  obtain ⟨⟨rounds, words⟩, code⟩ := big i
  exact ⟨⟨⟨by omega, lt_cellExp .., cellExp_lt_actExp ..⟩, code.le⟩, words, K i, E i, rounds,
    fun s hs => ⟨sim i s hs, (events ⟨i, s, hs⟩).trans (Nat.cast_le.2 (le ⟨i, s, hs⟩))⟩⟩

/-! ## The closing -/

private theorem levelCost_linExp_le (e : ℕ × ℕ × ℕ) (Q f : ℕ) :
    levelCost (linExp e Q.size f) 0 0 ≤ levelCost (linExp e 1 f) 0 0 * (Q + 1) ^ (e.2.1 * 21) := by
  have digits : 2 ^ Q.size ≤ 2 * (Q + 1) := Q.two_pow_size_le.trans (by omega)
  logs [levelCost, weight, linExp]

private theorem un_linExp {Γ : Ctx} {e f : Γ.ι → ℕ} (he : PolyU Γ e) (hf : PolyU Γ f) (d : ℕ × ℕ × ℕ) :
    PolyU Γ fun i => linExp d (e i) (f i) :=
  ((Poly.un_const _).un_add ((Poly.un_const _).un_mul he)).un_add ((Poly.un_const _).un_mul hf)

/-- The steps of the first part and of the round. -/
private theorem steps_le (F j j' n w : ℕ) :
    F * (2 ^ (19 * j) * (2 ^ actExp n.size w.size j * (actExp n.size w.size j + 1)) + (1 + 1) *
      (2 ^ (19 * j') * (2 ^ actExp (Nat.size 0) (Nat.size 0) j' * (actExp (Nat.size 0) (Nat.size 0) j' + 1)))) ≤
    (F + 1) * levelCost j n w * (n + w + 1) + F * 2 * levelCost j' 0 0 := by
  rw [mul_add, mul_assoc (F + 1), ← mul_assoc _ (1 + 1)]
  exact add_le_add (Nat.mul_le_mul F.le_succ (steps_le_levelCost ..))
    (Nat.mul_le_mul_left _ (by simpa using steps_le_levelCost j' 0 0))

/-- The round takes time polynomial in `Q`. -/
private theorem late_le {e : ℕ × ℕ × ℕ} {F Q f T : ℕ} (tail : F * 2 * levelCost (linExp e 1 f) 0 0 ≤ T) :
    F * 2 * levelCost (linExp e Q.size f) 0 0 ≤ (Q + 1) ^ (e.2.1 * 21) * T :=
  calc _ ≤ F * 2 * (levelCost (linExp e 1 f) 0 0 * (Q + 1) ^ (e.2.1 * 21)) :=
        Nat.mul_le_mul_left _ (levelCost_linExp_le ..)
    _ = (Q + 1) ^ (e.2.1 * 21) * (F * 2 * levelCost (linExp e 1 f) 0 0) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tail

private theorem shown_once {σ E : Type} {D : Display runSig E} {w step} {y : σ} {l out}
    (h : (chain w step 1 y).Shown D l (some out)) :
    ∃ o, (step y).Shown D l (some o) ∧ out = o.2.elim [] (fill (64 * w)) ++ [] := by
  obtain ⟨_, o, _, round, rest, rfl⟩ := shown_bind.1 h
  obtain ⟨_, last, rfl⟩ := shown_map.1 rest
  obtain ⟨rfl, rfl⟩ := shown_pure.1 last
  exact ⟨o, (List.append_nil _).symm ▸ round, rfl⟩

private theorem reads_filled {β : Type} [Enc β] {k : ℕ} {y : β} (h : leafCount y ≤ k) :
    objectCode y <+: bitList (word (64 * k) (fill (64 * k) (mark y) ++ [])) := by
  have len : (mark y).length ≤ 64 * k := (length_bitsOf y).trans_le (by omega)
  have same : word (64 * k) (fill (64 * k) (mark y) ++ []) = word _ (mark y) :=
    BitVec.eq_of_getLsbD_eq fun i hi => by rw [getLsbD_word, getLsbD_word]; simp [fill, hi]
  exact same ▸ prefix_bitList_word len

/-- The first part and the round show `t` and then `u a`, which returns `f a`; this is written. -/
private theorem shown_slowly {α β : Type} [Enc β] {t : Alg runSig α} {u : α → Alg noInterface β} {f : α → β}
    {x : BinaryTree} {k : ℕ} {B levels l out} (hB : Sees B levels)
    (sure : ∀ a, t.Out runLaws.ans a → (u a).Sure ⊤ (· = f a))
    (run : ((t.bind fun a => .pure (x, a)).bind (chain k (fun y => ((u y.2).bind fun A =>
      .pure (y, some (mark A))).subst fun q : Empty => q.elim) 1)).Shown (display B) l (some out)) :
    ∃ a, t.Out runLaws.ans a ∧ (t.bind fun a => (u a).subst fun q : Empty => q.elim).Shown (display B) l (some (f a)) ∧
      out = fill (64 * k) (mark (f a)) ++ [] := by
  obtain ⟨_, _, _, begun, rest, rfl⟩ := shown_bind.1 run
  obtain ⟨a, one, rfl⟩ := shown_map.1 begun
  obtain ⟨_, round, rfl⟩ := shown_once rest
  obtain ⟨A, two, rfl⟩ := shown_map.1 round
  have out := one.out hB.answers_display
  obtain rfl := (sure a out).subst_asked (fun q : Empty => q.elim) A (two.out hB.answers_display)
  exact ⟨a, out, one.bind two, rfl⟩

/-- The state of the round is the input and the result of the first part. -/
private theorem states_le {Γ : Ctx} {Q : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop}
    (state : Poly (states (Γ.allow Q) fun i (y : BinaryTree × α i) => y.1 = Γ.inp i ∧ P i y.2) fun p => p.2.1) :
    (states (Γ.allow Q) fun i (y : BinaryTree × α i) => y.1 = Γ.inp i ∧ P i y.2).Le ((Γ.ext α P).allow fun p => Q p.1)
      fun p => ⟨p.1, p.2.1.2, p.2.2.2⟩ :=
  have read := Ctx.allow_le.pull (PolyT.congr state.fst fun p => p.2.2.1).1
  (read.cut state.snd fun p => p.2.2.2).allow (fun p => Q p.1) ((PBd.allowed Γ Q).pull _)

/-- One program executes `t` and then, on its result `a`, the text `u i a` without calls, which returns `f i a`, in time
polynomial in `β` and in a number `Q` that is computed in binary. The quantum space does not depend on `Q`. -/
theorem Opens.slowly {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Word} (o : Opens Γ ps input) {same}
    (told : Indifferent same ps) {M W S S' : Γ.ι → ℝ} (hM : Gauge Γ M S same) (hW : Gauge Γ W S' same)
    (le : ∀ i, S' i ≤ S i) {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {t : ∀ i, Alg runSig (α i)} (h : Timed Γ runAll t M W) {Q : Γ.ι → ℕ} (hQ : Poly Γ Q)
    {β : Γ.ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {f : ∀ i, α i → β i}
    {u : ∀ i, α i → Alg noInterface (β i)}
    (hu : Brisk ((Γ.ext α fun i => (t i).Out runLaws.ans).allow fun p => Q p.1) (fun _ => ⊤) fun p => u p.1 p.2.1)
    (sure : ∀ i a, (t i).Out runLaws.ans a → (u i a).Sure ⊤ (· = f i a))
    (small : Small Γ β fun i y => ∃ a, (t i).Out runLaws.ans a ∧ f i a = y) :
    ∃ᵈ (P : Source₂) (C : ℕ) (D : ℕ), ∃ Λ, Levels same Λ ∧ ∀ i,
      let s : Setting (β i) := ⟨ps i, input i, objectCode⟩
      (∀ B, Sees B (Λ i) →
        Program.Executes s P.prog (((t i).bind fun a => (u i a).subst fun q : Empty => q.elim).Shown (display B))) ∧
      ∀ C' ≥ C, ReturnsWithin s P.prog ((S i + (Q i + 1) ^ D) * Γ.sz i ^ C') (S' i * Γ.sz i ^ C')
        (Below (((t i).bind fun a => .pure (f i a)).bind fun y => .pure (some y)) runLaws) := by
  obtain ⟨_, bound, small⟩ := small
  obtain ⟨e₀, fit⟩ := o.exists_pow bound
  let k i := Γ.sz i ^ e₀
  have reads i a (out : (t i).Out runLaws.ans a) := reads_filled ((small i _ ⟨a, out, rfl⟩).trans (fit e₀ le_rfl i))
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, _, factor, under⟩ := h.fits
  obtain ⟨n, w, hn, hw, sizes, d, acts, cells, fits⟩ := o.exists_fits hM hW factor told
  obtain ⟨lv, x, L, s, l, back, spans⟩ := o.level same told
  let I i (y : BinaryTree × α i) := y.1 = Γ.inp i ∧ (t i).Out runLaws.ans y.2
  have given : Poly Γ Γ.inp := ⟨.inp, o.short⟩
  have begins := h.feas.bind (k := fun i a => .pure (Γ.inp i, a)) (.pure (given.weaken.mk .var))
  have short : Small Γ _ I := (given.small.prod h.feas.small).mono fun _ _ => id
  obtain ⟨code, v, j, hv, hv₂, hj, hj₂, numbers, start⟩ := exists_first s (begins.le l) (short.le l) (hE.le l)
    (hB.le l) fun i => Spends.map ⟨events i, (under i).mono (fits i _)⟩ _
  let step i (y : BinaryTree × α i) := (u i y.2).bind fun A => .pure (y, some (mark A))
  have state : Poly (states (Γ.allow Q) I) fun p => p.2.1 :=
    have ⟨_, hz, small⟩ := short
    ⟨.inp, ((hz.allow Q).pull _).of_le fun p => small _ _ p.2.2⟩
  have block : PolyU Γ k := o.un_pow e₀
  obtain ⟨code', e, second⟩ := exists_quiet (I := I) (step := step) ((hu.le (states_le state)).bind
    (.pure (state.weaken.mk (Poly.some (.cons (.const true) (.val_prefixCode .var)))))) (back hv₂) block.bd
    fun i => (start i).1
  let j' i := linExp e (Q i).size (Γ.sz i).size
  have exponent : PolyU Γ j' := un_linExp hQ.un_size o.unary.toPoly.un_size e
  obtain ⟨c₀, a₀, first⟩ := exists_numbers s ((hn.mk hw).le l) hj (.const (0, 0)) (exponent.le l) hv
    (block.toPoly.le l) (.const 1)
  let P : Source₂ := ⟨⟨⟨lv, c₀, a₀⟩, code, none⟩, code', true⟩
  let F i := P.cost x (L i)
  have hF : PBd Γ F := back (pbd_cost s.level P x)
  obtain ⟨C₁, scaled⟩ := o.exists_time ((hF.add (.const 1)).mul (pbd_levelCost (back hj₂) hn hw))
  obtain ⟨C₂, tail⟩ := o.exists_pow ((hF.mul (.const 2)).mul
    (pbd_levelCost (pbd_two_pow_linExp (.const (2 ^ 1)) PBd.sz.two_pow_size e) (.const 0) (.const 0)))
  refine ⟨P, max (C₁ + (d + 1)) C₂, e.2.1 * 21, _, .one ((sizes.mk (numbers.mk (Spans.indifferent spans told))).comp
    fun ((n, w), (_, j), L) => levelOf n w j L), fun i => ?_⟩
  obtain ⟨-, words, stage, carried⟩ := start i
  obtain ⟨_, first⟩ := first i
  obtain ⟨stage', room, K, E', rounds, sim⟩ := second i (j' i) rfl
  have begun : ((t i).bind fun a => .pure (Γ.inp i, a)).Sure runLaws.ans (I i) :=
    Sure.bind (fun _ => id) fun _ out => .pure ⟨rfl, out⟩
  have enacted := P.enacted (O := k i) (levels := {levelOf (n i) (w i) (j i) (L i)})
    (levels' := {levelOf (n i) (w i) (j i) (L i)}) (spans i) .none first stage stage'.toPacks words room carried
    begun (step := fun y => (step i y).subst fun q : Empty => q.elim) (by rintro y hy _ ⟨_, -, rfl⟩; exact hy) rfl
    fun B _ y l hy hl => reveals_quiet rfl stage' (hl ▸ (sim y hy).1) (sim y hy).2 rounds B
  refine ⟨fun B hB => .of_spells (enacted.enacted subset_rfl B hB _ le_rfl) ?_, fun C' hC => ?_⟩
  · rintro _ _ _ run rfl
    obtain ⟨a, out, shown, rfl⟩ := shown_slowly hB (sure i) run
    exact ⟨_, shown, reads i a out⟩
  obtain ⟨time, space⟩ := Opens.add_le (o.two i) (acts i) (cells i) (le i)
  have run := P.performs (spans i) .none first stage stage'.toPacks words room carried begun
    (step := fun y => .pure (y, some (mark (f i y.2)))) (fun _ hy => .pure hy)
    (fun y l hy hl => averages_quiet rfl stage' (hl ▸ (sim y hy).1) (sim y hy).2 rounds
      ((sure i _ hy.2).bind fun _ e => .pure (e ▸ rfl))) le_rfl
    ((qubits_le_levelCost _ (n i) _).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (F i).succ_pos)))
    (qubitsWithin_quiet rfl _ _)
  refine Machine.Performs.returnsWithin (s := ⟨ps i, input i, objectCode⟩) (t := (t i).bind fun a => .pure (f i a))
    (w := fun y => fill (64 * k i) (mark y) ++ []) (unique_objectCode rfl)
    (Sure.bind (fun _ => id) fun a out => .pure (reads i a out)) ?_ (scaled i space ((le_max_left ..).trans hC))
    { run with mean := run.mean }
  have late := late_le (Q := Q i) (tail C' ((le_max_right ..).trans hC) i)
  exact (Nat.cast_le.2 (steps_le ..)).trans ((Nat.cast_add ..).trans_le ((add_le_add
    (scaled i time ((le_max_left ..).trans hC)) (mod_cast late)).trans_eq (add_mul ..).symm))

end Long

end QL
