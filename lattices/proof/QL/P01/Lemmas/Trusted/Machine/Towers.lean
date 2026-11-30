/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Lemmas.Trusted.Machine.Messages
public import QL.P01.Lemmas.Trusted.Machine.Room
public import QL.P01.Lemmas.Trusted.Machine.Absorb
public import QL.P01.Desk.Host
import QL.P01.RankTwo.Base
import QL.Num.Logs.Basic
public import QL.Text.Alg.Hosted.Shown

/-! # Lemma 23.6, the tower of programs of Proposition 23.5 and Remark 23.8 on the trusted machine -/

public section

namespace QL.Part3

open Alg Common Approx ModuleLattices _root_.QL.RankTwo
open scoped ENNReal NNReal

variable {k cs ca e : ℕ} {H : ℕ → Crypto.Prog Empty Empty → (G B : Crypto.Prog Machine.Names Empty) →
  Crypto.Prog Machine.Names Empty} {c : ℕ → ℕ}

/-! ## Lemma 23.3 for the calls to the rank-two oracle -/

theorem ShortAnswers.bitSize_lt (short : ShortAnswers ca) (q : Query (EN k)) (y) (correct : q.Correct (a0 (2 ^ k)) y) :
    bitSize y < (2 * leafCount q) ^ ca + 1 :=
  Nat.lt_succ_of_le (((Nat.le_succ _).trans_eq (length_bitsOf y)).trans (short _ _ (isA0_a0 k) q y (.inl correct)))

variable (H c) in
/-- The host of Lemma 23.3, whose text is not much longer than those of its guests. -/
@[expose] def IsHost : Prop :=
  HostsLetters H c ∧ ∀ e R G B, (H e R G B).length ≤ R.length + G.length + B.length + c e

section
variable {α β : Type} [Enc α] [Enc β] {G B : Crypto.Prog Machine.Names Empty} {R : Crypto.Prog Empty Empty} {x : α}
  {good good' : β → Prop} {D D' D₁ b b' b₁ B₁ β' T₀ w z : ℕ}

theorem SolvesBySamples.mono {T T₁ : ℝ≥0∞} (h : SolvesBySamples G cs x good D b T) (hD : D ≤ D₁) (hB : b ≤ B₁)
    (hT : T ≤ T₁) : SolvesBySamples G cs x good D₁ B₁ T₁ :=
  SolvesByLetters.mono h (fun _ ⟨valid, pos, dim, short⟩ => ⟨valid, pos, dim.trans hD, short.trans hB⟩)
    (fun _ => id) hT

theorem SolvesBySamples.imp {T : ℝ≥0∞} (h : SolvesBySamples G cs x good D b T) (out : ∀ y, good y → good' y) :
    SolvesBySamples G cs x good' D b T := SolvesByLetters.mono h (fun _ => id) out le_rfl

/-- A program that executes a text solves what the text solves, if the solutions are short. -/
theorem Samples.solves {t : Alg SamplingAndCoins β} {T : ℝ} (h : Samples G cs x t good D b T)
    (short : ∀ y, good y → bitSize y < w) :
    SolvesBySamples G cs x good D b (.ofReal T) := by
  have spoken_sure q :
      (spoken q).Sure (Letter.possible (samplers cs)) (((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins) q) := by
    obtain I | n := q
    · rintro _ ⟨_, ⟨_, ⟨μ, mem, rfl⟩, drawn⟩, rfl⟩
      obtain ⟨y, occurs, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
      exact mem y occurs
    · exact fun _ _ => trivial
  refine .of_text h.classical h.executes h.begun (Asks.subst_asked (fun q _ => spoken_sure q) ?_)
    (h.outputs.subst_asked fun _ _ _ _ => trivial) h.steps short
  rintro (I | n) asked
  exacts [.bind (.ask (h.calls _ asked)) fun _ _ => .pure, .ask trivial]

variable {t : Alg (Two (EN k)) β} {a₀ : ℚ}

/-- With a correct rank-two oracle, whose answers to `q` have at most `u q` bits. -/
private theorem Consults.solves (h : Consults G cs a₀ x t good D b b' T₀) (sure : t.Sure ⊤ good')
    (short : ∀ y, good' y → bitSize y < w) :
    ∃ u : Query (EN k) → ℕ, (∀ q y, q.Correct a₀ y → bitSize y ≤ u q) ∧ ∀ u' ≤ u,
      SolvesByLetters G x (bothLaws (.on (IsBrief cs)) (.on (correct a₀)))
        (bothLaws (gaussOn (IsBrief cs)) (.on (correct a₀))) (Sum.elim (bitSize · ^ cs) u')
        (Sum.elim (fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D ∧ bitSize I ≤ b) (bitSize · ≤ b'))
        (fun y => good y ∧ good' y) T₀ := by
  obtain ⟨u, room, steps, -⟩ := h.steps
  have fewer : ∀ y, bothLaws (.on (IsBrief cs)) (.on (correct (E := EN k) a₀)) y ⊆ bothLaws (.on (IsBrief cs)) (.on ⊤) y
    | .inl _ => le_rfl
    | .inr _ => Set.image_mono fun _ _ _ _ => trivial
  have spoken_sure (q : (Two (EN k)).Query) :
      (spokenTwo q).Sure (Letter.possible (bothLaws (.on (IsBrief cs)) (.on (correct a₀))))
        ((((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins).add (correct a₀)) q) := by
    obtain (I | n) | q := q
    case inl.inr => exact fun _ _ => trivial
    all_goals
      rintro _ ⟨_, ⟨_, ⟨μ, mem, rfl⟩, drawn⟩, rfl⟩
      obtain ⟨y, occurs, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
      exact mem y occurs
  refine ⟨u, room, fun u' le => .of_text h.classical (fun m => (h.executes m).mono fun l o _ run said =>
    ⟨o, Behavior.to_loose (run.imp_right (.imp_right fun lost n kept => lost n (kept.mono fewer))), said⟩)
    (fun O T r hr ⟨n, kept⟩ => h.begun O T r hr ⟨n, kept.mono fewer⟩)
    (Asks.subst_asked (fun q _ => spoken_sure q) ?_) ((h.outputs.and sure).subst_asked fun _ _ _ _ => trivial)
    (steps.anti fun | .inl _ => le_rfl | .inr q => le q) fun y both => short y both.2⟩
  rintro ((I | n) | q) asked
  · have posed := h.instances.of_top _ asked
    exact .bind (.ask ⟨posed.1, posed.2.1, posed.2.2, h.lengths _ asked⟩) fun _ _ => .pure
  exacts [.ask trivial, .bind (.ask (h.lengths _ asked)) fun _ _ => .pure]

/-- The sum of Lemma 23.3 is `T₀ + T₀ T`; the number `z` bounds all lengths. -/
private theorem steps_le {l t n T₀ z c : ℕ} {T : ℝ≥0} (four : 4 ≤ z) (texts : l + 2 * t ≤ 3 * z) (long : n ≤ 4 * z)
    (outer : T₀ ≤ z) : ((l + 2 * t + n ^ c * (T₀ + T₀ * ⌈T⌉₊ + 1) : ℕ) : ℝ≥0∞) ≤ z ^ (2 * c + 3) * (1 + T) := by
  have words : n ^ c ≤ z ^ (2 * c) := (Nat.pow_le_pow_left (by nlinarith) c).trans_eq (pow_mul ..).symm
  have pos : 1 ≤ z ^ (2 * c) := Nat.pow_pos (by omega)
  have whole : l + 2 * t + n ^ c * (T₀ + T₀ * ⌈T⌉₊ + 1) ≤ z ^ (2 * c) * z * (5 + ⌈T⌉₊) :=
    calc _ ≤ z ^ (2 * c) * (3 * z) + z ^ (2 * c) * (z + z * ⌈T⌉₊ + z) :=
          Nat.add_le_add (texts.trans (Nat.le_mul_of_pos_left _ pos)) (by gcongr; omega)
      _ = _ := by ring
  have round : (5 + ⌈T⌉₊ : ℝ≥0) ≤ z ^ 2 * (1 + T) :=
    calc (5 + ⌈T⌉₊ : ℝ≥0) ≤ 5 + (T + 1) := add_le_add_right (Nat.ceil_lt_add_one zero_le).le _
      _ ≤ 5 + (T + 1) + (10 + 15 * T) := le_self_add
      _ = 4 ^ 2 * (1 + T) := by ring
      _ ≤ _ := by gcongr; exact_mod_cast four
  calc _ ≤ ((z ^ (2 * c) * z * (5 + ⌈T⌉₊) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast whole
    _ ≤ ((z ^ (2 * c) * z * (z ^ 2 * (1 + T)) : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ = _ := by push_cast; ring

/-- The address of a message takes at most four bits. -/
private theorem bitSize_tagged {I J : Type} [Enc I] [Enc J] :
    ∀ y : I ⊕ J, bitSize y ≤ Sum.elim bitSize bitSize y + 4
  | .inl y => by
    have whole : bitSize (.inl y : I ⊕ J) + 1 = 2 * (1 + leafCount y) := length_bitsOf _
    have part : bitSize y + 1 = 2 * leafCount y := length_bitsOf y
    exact (by omega : bitSize (.inl y : I ⊕ J) ≤ bitSize y + 4)
  | .inr y => by
    have whole : bitSize (.inr y : I ⊕ J) + 1 = 2 * (1 + 1 + leafCount y) := length_bitsOf _
    have part : bitSize y + 1 = 2 * leafCount y := length_bitsOf y
    exact (by omega : bitSize (.inr y : I ⊕ J) ≤ bitSize y + 4)

/-- The calls of `G` to the rank-two oracle are answered by the rank-two algorithm `B`. -/
theorem Consults.host (host : IsHost H c) (h : Consults G cs (a0 (2 ^ k)) x t good D b b' T₀) (short : ShortAnswers ca)
    (he : ca ≤ e) (room : Rooms R e x good' w) (sure : t.Sure ⊤ good') {T : ℝ≥0}
    (inner : SolvesPlanes B cs k β' D' b₁ T) (fits : b' ≤ β') (dim : D ≤ D₁ ∧ D' ≤ D₁) (bits : b ≤ B₁ ∧ b₁ ≤ B₁)
    (classical : B.classical) (many : 16 ≤ z)
    (large : R.length + G.length ≤ z ∧ bitSize x ≤ z ∧ w ≤ z ∧ T₀ ≤ z ∧ b ≤ z ∧ b ^ cs ≤ z ∧ b' ≤ z ∧
      (b' + 2) ^ e ≤ z) :
    SolvesBySamples (H e R G B) cs x (fun y => good y ∧ bitSize y ≤ 64 * w) D₁ B₁
      (B.length + z ^ (2 * (2 * c e + e + 3) + 3) * (1 + T)) := by
  obtain ⟨texts, input, output, outer, posed, answered, asked, returned⟩ := large
  obtain ⟨w', time, room, words, quick⟩ := room
  obtain ⟨u, long, solves⟩ := h.solves sure room.2.2
  let u' (q : Query (EN k)) := min (u q) ((bitSize q + 2) ^ e)
  have brief q y (correct : q.Correct (a0 (2 ^ k)) y) : bitSize y ≤ u' q := le_min (long q y correct) <|
    calc bitSize y ≤ (2 * leafCount q) ^ ca :=
          ((Nat.le_succ _).trans_eq (length_bitsOf y)).trans (short _ _ (isA0_a0 k) q y (.inl correct))
      _ ≤ (bitSize q + 2) ^ ca := Nat.pow_le_pow_left ((length_bitsOf q).ge.trans (Nat.le_succ _)) _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) he
  replace solves := solves u' fun _ => min_le_left ..
  have hosted := host.1.coarse (O := (bothSig k).Answer) (e := e) (R := R) (B := B)
    (ok' := fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D₁ ∧ bitSize I ≤ B₁) (kind := fun _ => ()) (n := fun _ => T₀)
    (T := fun _ => ⌈T⌉₊) (w := w') (t := time) (b := z + 4) (S := T₀ + T₀ * ⌈T⌉₊)
    ⟨solves, classical, fun _ => solves.steps.calls _, fun q ok => ⟨min_le_right .., ?inner⟩,
      fun I ok => ⟨ok.1, ok.2.1, ok.2.2.1.trans dim.1, ok.2.2.2.trans bits.1⟩, ?sub, fun q => ?total, ?short,
      room.imp_right (.imp_right fun fit y both => fit y both.2)⟩ (by simp)
  case inner =>
    exact SolvesByLetters.mono ((inner q (le_trans ok fits)).mono dim.2 bits.2 (mod_cast Nat.le_ceil T)) (fun _ => id)
      (fun y correct => ⟨.pure y, fun _ drawn => (PMF.mem_support_pure_iff ..).1 drawn ▸ correct, PMF.pure_map ..⟩)
      le_rfl
  case sub =>
    rintro (I | q)
    exacts [Set.image_mono fun _ mem => mem.2, le_rfl]
  case total =>
    obtain ⟨μ, mem⟩ := nonempty_gaussTwo (isA0_a0 k) (.inr q)
    refine ⟨_, ⟨μ, mem, rfl⟩, fun y drawn => ?_⟩
    obtain ⟨_, drawn, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 drawn
    exact brief q y (mem y drawn)
  case short =>
    have told {γ : Type} (μ : PMF γ) : μ.map some none = 0 := by simp
    rintro (I | q) ok
    · refine ⟨(bitSize_tagged _).trans (Nat.add_le_add_right (ok.2.2.2.trans posed) 4),
        le_add_right ((Nat.pow_le_pow_left ok.2.2.2 cs).trans answered), ?_⟩
      rintro _ ⟨μ, mem, rfl⟩
      refine ⟨told μ, fun y drawn => ?_⟩
      obtain ⟨_, drawn, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 drawn
      exact mem.2 y drawn ok.1 ok.2.1
    · refine ⟨(bitSize_tagged _).trans (Nat.add_le_add_right (le_trans ok asked) 4), le_add_right
        ((min_le_right ..).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right ok 2) e).trans returned)), ?_⟩
      rintro _ ⟨μ, mem, rfl⟩
      refine ⟨told μ, fun y drawn => ?_⟩
      obtain ⟨_, drawn, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 drawn
      exact brief q y (mem y drawn)
  refine SolvesByLetters.mono hosted (fun _ => id)
    (fun y both => ⟨both.1, (room.2.2 y both.2).le.trans (Nat.mul_le_mul_left _ words)⟩)
    (le_trans (le_of_eq ?_) (add_le_add_right
    (steps_le (l := R.length + G.length) (t := time) (n := bitSize x + w' + (z + 4) + 2) (by omega) (by omega)
      (by omega) outer) _))
  push_cast
  ring

end

/-- The exponent of the steps of the host, if `a` is that of the lengths and of the steps of the first guest. -/
@[expose] def hostExp (c : ℕ → ℕ) (e cs a : ℕ) : ℕ := (a + 2) * (cs + e + 1) * (2 * (2 * c e + e + 3) + 3)

theorem le_hostExp {a : ℕ} : a + 2 ≤ hostExp c e cs a :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- The same, if the bounds are powers of a number `N`. -/
theorem Consults.host_pow {α β : Type} [Enc α] [Enc β] {G B R} {x : α} {t : Alg (Two (EN k)) β} {good good' : β → Prop}
    {D D' D₁ b b' b₁ B₁ β' T₀ w N a : ℕ} (host : IsHost H c) (h : Consults G cs (a0 (2 ^ k)) x t good D b b' T₀)
    (short : ShortAnswers ca) (he : ca ≤ e) (room : Rooms R e x good' w) (sure : t.Sure ⊤ good') {T : ℝ≥0}
    (inner : SolvesPlanes B cs k β' D' b₁ T) (fits : b' ≤ β') (dim : D ≤ D₁ ∧ D' ≤ D₁) (bits : b ≤ B₁ ∧ b₁ ≤ B₁)
    (classical : B.classical) (four : 4 ≤ N) (texts : R.length + G.length ≤ a) (input : bitSize x ≤ N)
    (large : w ≤ N ^ a ∧ T₀ ≤ N ^ a ∧ b ≤ N ^ a ∧ b' ≤ N ^ a) :
    SolvesBySamples (H e R G B) cs x (fun y => good y ∧ bitSize y ≤ 64 * w) D₁ B₁
      (B.length + N ^ hostExp c e cs a * (1 + T)) := by
  have power {i} (le : i ≤ (a + 2) * (cs + e + 1)) : N ^ i ≤ N ^ ((a + 2) * (cs + e + 1)) :=
    Nat.pow_le_pow_right (by omega) le
  have factor : a + 2 ≤ (a + 2) * (cs + e + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have first : N ^ a ≤ N ^ ((a + 2) * (cs + e + 1)) := power (by omega)
  have one : N ≤ N ^ ((a + 2) * (cs + e + 1)) := (pow_one N).ge.trans (power (by omega))
  have two : b' + 2 ≤ N ^ (a + 2) := by
    have pos : 0 < N ^ a := Nat.pow_pos (by omega)
    have := Nat.mul_le_mul_left (N ^ a) (Nat.pow_le_pow_left four 2)
    rw [pow_add]
    omega
  have hosted := h.host host short he room sure inner fits dim bits classical
    ((Nat.pow_le_pow_left four 2).trans (power (by omega)))
    ⟨(texts.trans (Nat.lt_pow_self (by omega)).le).trans first, input.trans one, large.1.trans first,
      large.2.1.trans first, large.2.2.1.trans first,
      (Nat.pow_le_pow_left large.2.2.1 cs).trans ((pow_mul ..).ge.trans (power (by gcongr <;> omega))),
      large.2.2.2.trans first, (Nat.pow_le_pow_left two e).trans ((pow_mul ..).ge.trans (power (by gcongr; omega)))⟩
  rwa [Nat.cast_pow, ← pow_mul] at hosted

/-! ## Lemma 23.6 -/

theorem two_le_bitSize_query (q : Query (EN k)) : 2 ≤ bitSize q := two_le_bitSize (x := (q.data, q.x))

/-- Step 1, last part: the steps are bounded in every run (`AnswersAtOnce`), so also on average. -/
theorem RankTwo.planeBase {F} {C : ℕ → ℕ} (h : RankTwo F C) (cs : ℕ) : PlaneBase F cs (3 * C cs) := fun q β hq => by
  have two : 2 ≤ β := (two_le_bitSize_query q).trans hq
  have bits : q.bits ≤ β ^ 2 := ((BitsLe.le (q.data, q.x)).trans
    (Nat.mul_le_mul_left 2 ((leafCount_le_length_bitsOf q).trans hq))).trans (by nlinarith)
  have run := h.answerer cs 0 q _ bits
  have power : (β ^ 2) ^ C cs ≤ β ^ (3 * C cs) := (pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine { run with
    outputs := run.outputs.mono fun y correct => correct _ (mod_cast (isA0_a0 0).le)
    calls := (base_asks q _).of_top
    steps := fun K speaks kept => ⟨(run.steps K speaks kept).terminates, fun T => le_trans ?_ (Tape.mean_le
      (K := K.law) (P := F) (ps := [(wordsOf q).length]) (T := T) (input := wordsOf q) (m := 0) fun _ => le_rfl)⟩ }
  rw [OracleLaw.mean_classical run.classical, OracleLaw.mean_classical run.classical]
  refine ENNReal.tsum_le_tsum fun tr => ?_
  obtain never | possible := eq_or_ne (K.law.chance tr) 0
  · simp [never]
  refine mul_le_mul_right (iSup_mono fun O => iSup₂_mono fun r hr => iSup_mono fun ⟨_, side⟩ => ?_) _
  rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  exact_mod_cast (h.base cs q _ bits O T r hr
    ((side ▸ kept tr possible).mono fun _ => Set.image_mono fun _ mem => mem.2)).trans power

/-- One constant for both parts of Step 1. -/
theorem planeSteps_add {F₀ F} {C₀ C : ℕ} (first : PlaneBase F₀ cs C₀) (next : PlaneStep F cs C) :
    PlaneBase F₀ cs (C₀ + C) ∧ PlaneStep F cs (C₀ + C) := by
  refine ⟨fun q β hq => (first q β hq).mono (fun _ => id) le_rfl le_rfl ?_, fun k q β hq => ?_⟩
  · exact_mod_cast Nat.pow_le_pow_right (two_pos.trans_le ((two_le_bitSize_query q).trans hq)) (Nat.le_add_right ..)
  have pos : 0 < β := two_pos.trans_le ((two_le_bitSize_query q).trans hq)
  have up {x : ℕ} (hx : 0 < x) : x ^ C ≤ x ^ (C₀ + C) := Nat.pow_le_pow_right hx (Nat.le_add_left ..)
  have step := next k q β hq
  exact { step with
    instances := step.instances.mono fun
      | .inl I => OnInstance.mono (up (by positivity)) I
      | .inr _ => id
    lengths := step.lengths.mono fun
      | .inl (.inl _) | .inr _ => fun short => le_trans short (up (by positivity))
      | .inl (.inr _) => id
    steps := step.steps.imp fun _ steps => ⟨steps.1, fun K speaks kept =>
      (steps.2.1 K speaks kept).mono (mod_cast up (by positivity)),
      fun O n r hr kept => (steps.2.2 O n r hr kept).trans (up (by positivity))⟩ }

section
variable {R : Crypto.Prog Empty Empty} {F₀ F : Crypto.Prog Machine.Names Empty} {C C₀ p : ℕ} (host : IsHost H c)
  (short : ShortAnswers ca) (he : ca ≤ e)
  (rooms : ∀ k (q : Query (EN k)) β, bitSize q ≤ β → Rooms R e q (q.Correct (a0 (2 ^ k))) (β ^ p))
  (first : PlaneBase F₀ cs C₀) (next : PlaneStep F cs C)

include host in
private theorem length_tower (k : ℕ) :
    (planeTower (H e R) F₀ F k).length ≤ (k + 1) * (F₀.length + R.length + F.length + c e) := by
  induction k with
  | zero => exact le_trans (by omega : F₀.length ≤ _) (one_mul _).ge
  | succ k ih => exact (host.2 ..).trans (by rw [add_mul (k + 1)]; omega)

variable (cs e H R F₀ F C) in
/-- From a bound `T` for RankTwo_(N/2) to the bound `(2Nβ')^g (1 + T)` for RankTwo_N; the sampling instances are those
of Step 1 (ii) and those of RankTwo_(N/2). -/
private def Climbs (g : ℕ) : Prop := ∀ k β' D b (T : ℝ≥0),
  SolvesPlanes (planeTower (H e R) F₀ F k) cs k ((2 * 2 ^ (k + 1)) ^ g) D b T →
    SolvesPlanes (planeTower (H e R) F₀ F (k + 1)) cs (k + 1) β' (max ((2 * 2 ^ (k + 1)) ^ C) D)
      (max ((2 * 2 ^ (k + 1) * β') ^ C) b) ((2 * 2 ^ (k + 1) * β') ^ g * (1 + T) : ℝ≥0)

include host short he rooms next in
/-- Proof of Lemma 23.6, Step 2: the first inequality. -/
private theorem exists_climbs : ∃ g, C ≤ g ∧ C₀ ≤ g ∧ Climbs cs e H R F₀ F C g := by
  obtain ⟨s, sample⟩ := exists_short_query
  obtain ⟨a, texts, times, words⟩ : ∃ a, F₀.length + R.length + F.length + c e ≤ a ∧ C + C₀ + s ≤ a ∧ p ≤ a :=
    ⟨_, le_max_left .., le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  have exponent : a + 2 ≤ hostExp c e cs a := le_hostExp
  refine ⟨hostExp c e cs a + 1, by omega, by omega, fun k β' D b T inner q hq => ?_⟩
  have two : 2 ≤ β' := (two_le_bitSize_query q).trans hq
  have level : k + 2 ≤ 2 * 2 ^ (k + 1) := by have := (k + 1).lt_two_pow_self; omega
  obtain ⟨q₀, brief⟩ := sample k
  have classical := (inner q₀ (brief.trans ((Nat.pow_le_pow_left (by omega) s).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))).classical
  have step := next k q β' hq
  dsimp only at step
  rw [show (2 * 2 ^ (k + 1) : ℝ≥0) = (2 * 2 ^ (k + 1) : ℕ) by push_cast; rfl]
  generalize 2 * 2 ^ (k + 1) = M at *
  have left : M ≤ M * β' := Nat.le_mul_of_pos_right _ (by omega)
  have right : β' ≤ M * β' := Nat.le_mul_of_pos_left _ (by omega)
  have up {x i} (le : x ≤ M * β') (hi : i ≤ a) : x ^ i ≤ (M * β') ^ a :=
    (Nat.pow_le_pow_left le i).trans (Nat.pow_le_pow_right (by omega) hi)
  have tower : (planeTower (H e R) F₀ F k).length ≤ (M * β') ^ hostExp c e cs a :=
    calc _ ≤ M * β' * (M * β') ^ a := (length_tower host k).trans
          (Nat.mul_le_mul (by omega) (texts.trans (Nat.lt_pow_self (by omega)).le))
      _ ≤ _ := (pow_succ' ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ((step.host_pow host short he (rooms _ q β' hq) step.outputs inner (Nat.pow_le_pow_right (by omega) (by omega))
    ⟨le_max_left .., le_max_right ..⟩ ⟨le_max_left .., le_max_right ..⟩ classical (by nlinarith) (by omega)
    (hq.trans right)
    ⟨up right words, up le_rfl (by omega), up le_rfl (by omega), up left (by omega)⟩).imp fun _ => And.left).mono
      le_rfl le_rfl ?_
  calc _ ≤ (M * β' : ℕ) ^ hostExp c e cs a * (1 + T) + (M * β' : ℕ) ^ hostExp c e cs a * (1 + T : ℝ≥0∞) :=
        add_le_add_left (le_mul_of_le_of_one_le (mod_cast tower) le_self_add) _
    _ = 2 * ((M * β' : ℕ) ^ hostExp c e cs a * (1 + T)) := (two_mul _).symm
    _ ≤ (M * β' : ℕ) * ((M * β' : ℕ) ^ hostExp c e cs a * (1 + T)) := mul_le_mul_left (mod_cast two.trans right) _
    _ = _ := by push_cast; ring

include short first in
/-- Proof of Lemma 23.6, Step 1, last part. -/
private theorem solves_base {g : ℕ} (le : C₀ ≤ g) (β' : ℕ) :
    SolvesPlanes (planeTower (H e R) F₀ F 0) cs 0 β' 0 0 (β' ^ g : ℝ≥0) := fun q hq =>
  ((first q β' hq).solves (short.bitSize_lt q)).mono le_rfl le_rfl <| by
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact_mod_cast Nat.pow_le_pow_right (two_pos.trans_le ((two_le_bitSize_query q).trans hq)) le

include host short he rooms first next in
/-- Lemma 23.6 on the trusted machine: the second inequality follows from the first by the induction of Step 2. -/
theorem towerTimes : TowerTimes (H e R) F₀ F cs := by
  obtain ⟨g, -, base, step⟩ := exists_climbs (F₀ := F₀) (C₀ := C₀) host short he rooms next
  have recurrence k (β' : ℕ) : towerTime (H e R) F₀ F cs (k + 1) β' ≤ (2 * 2 ^ (k + 1) * β') ^ g *
      (1 + towerTime (H e R) F₀ F cs k ((2 * 2 ^ (k + 1)) ^ g)) := by
    obtain rfl | one := β'.eq_zero_or_pos
    · exact (iInf₂_le 0 ⟨0, 0, fun q hq => absurd ((two_le_bitSize_query q).trans hq) (by omega)⟩).trans (by simp)
    rw [towerTime, towerTime]
    simp only [ENNReal.add_iInf]
    rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
    refine le_iInf fun T => ?_
    rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
    exact le_iInf fun ⟨D, b, inner⟩ => (iInf₂_le _ ⟨_, _, step k β' D b T inner⟩).trans_eq (by push_cast; rfl)
  refine ⟨g, 3 * (g + g * g + 1), fun k β' => ⟨by exact_mod_cast recurrence k β', ?_⟩⟩
  have second := le_of_recurrence (c := g) (e := g) (b := g) (t := towerTime (H e R) F₀ F cs)
    (fun β => (iInf₂_le _ ⟨_, _, solves_base short first base β⟩).trans_eq (by push_cast; rfl))
    (fun k β => mul_pow (2 * 2 ^ (k + 1) : ℝ≥0∞) β g ▸ recurrence k β) (k + 1) β'
  exact_mod_cast second

/-- The bound for the steps that the recurrence gives. -/
private noncomputable def climbed (g : ℕ) : ℕ → ℕ → ℝ≥0
  | 0, β' => β' ^ g
  | k + 1, β' => (2 * 2 ^ (k + 1) * β') ^ g * (1 + climbed g k ((2 * 2 ^ (k + 1)) ^ g))

include short first in
/-- Proof of Lemma 23.6, Step 3: the sampling instances within the calls have at most `(2N)^(C + C g)` bits. -/
private theorem Climbs.levels {g : ℕ} (step : Climbs cs e H R F₀ F C g) (base : C₀ ≤ g) (k β' : ℕ) :
    SolvesPlanes (planeTower (H e R) F₀ F k) cs k β' ((2 * 2 ^ k) ^ C)
      (max ((2 * 2 ^ k * β') ^ C) ((2 * 2 ^ k) ^ (C + C * g))) (climbed g k β') := by
  induction k generalizing β' with
  | zero => exact fun q hq => (solves_base short first base β' q hq).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl
  | succ k ih =>
    have up : 2 * 2 ^ k ≤ 2 * 2 ^ (k + 1) := by omega
    refine fun q hq => (step k β' _ _ _ (ih _) q hq).mono (max_le le_rfl (Nat.pow_le_pow_left up C))
      (max_le_max_left _ (max_le ?_ (Nat.pow_le_pow_left up _))) le_rfl
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ up) C).trans_eq (by ring)

include host short he rooms first next in
/-- The properties of Proposition 23.5 for the tower of programs. -/
theorem towerAnswers : TowerAnswers (H e R) F₀ F cs := by
  obtain ⟨g, large, base, step⟩ := exists_climbs (F₀ := F₀) (C₀ := C₀) host short he rooms next
  refine ⟨3 * (g + g * g + 1), fun k β' q hq => ?_⟩
  have one : 1 ≤ β' := one_le_two.trans ((two_le_bitSize_query q).trans hq)
  have up {x i : ℕ} (hx : 0 < x) (hi : i ≤ g + g * g) : x ^ i ≤ x ^ (3 * (g + g * g + 1)) :=
    Nat.pow_le_pow_right hx (by omega)
  refine (step.levels short first base k β' q hq).mono (up (by positivity) (by omega))
    (max_le (up (by positivity) (by omega)) ((up (by positivity) (by gcongr)).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ one) _))) ?_
  refine (le_of_recurrence (t := fun k β => climbed g k β) (c := g) (e := g) (b := g)
    (fun β => (ENNReal.coe_pow ..).le) (fun k β => by rw [climbed, mul_pow]; push_cast; rfl) k β').trans ?_
  push_cast
  exact mul_le_mul_right (mod_cast up one (Nat.le_add_right ..)) _

end

/-! ## Remark 23.8 -/

/-- From the bound of the host to the printed one: the length of `B` is at most its time on an input `q`. -/
theorem SolvesBySamples.printed {α β : Type} [Enc α] [Enc β] {P B} {x : α} {good : β → Prop} {D b β' D' b' N M E C : ℕ}
    {t : ℝ≥0} (h : SolvesBySamples P cs x good D b (B.length + N ^ E * (1 + t)))
    (inner : SolvesPlanes B cs k β' D' b' t) {q : Query (EN k)} (short : bitSize q ≤ β') (two : 2 ≤ N) (le : N ≤ M)
    (hC : E + 2 ≤ C) (one : 1 ≤ t) :
    SolvesBySamples P cs x good D b (t * M ^ C) := by
  have power : 1 + 2 * N ^ E ≤ M ^ C :=
    calc 1 + 2 * N ^ E ≤ N ^ E * N ^ 2 := by
          nlinarith [Nat.pow_pos (n := E) (show 0 < N by omega), Nat.pow_le_pow_left two 2]
      _ ≤ M ^ C := (pow_add ..).ge.trans ((Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right (by omega) hC))
  refine SolvesBySamples.mono (SolvesByLetters.absorb (inner q short).steps h) le_rfl le_rfl ?_
  calc (t + N ^ E * (1 + t) : ℝ≥0∞) ≤ t + N ^ E * (t + t) := by gcongr; exact_mod_cast one
    _ = t * (1 + 2 * N ^ E : ℕ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_right (mod_cast power) _

/-- A power of `m_*` is at most `m_*` for a larger constant. -/
private theorem mStarOver_pow_le {δ c e C : ℕ} {η : ℚ} (hδ : 1 ≤ δ) (h₀ : 0 < η) (h₁ : η ≤ 1) (hC : e * (c + 1) ≤ C) :
    mStarOver c k δ η ^ e ≤ mStarOver C k δ η := by
  have twice : (mStarOver c k δ η : ℝ) ≤ 2 * ((2 * 2 ^ k / η) ^ (c * δ ^ 2) * 2 ^ (c * δ ^ 4)) := by
    rw [mStarOver]
    logs
  have four : 1 ≤ δ ^ 4 := Nat.pow_pos hδ
  refine Nat.cast_le.1 (le_trans ?_ (pow_mul_pow_le_mStarOver h₀ h₁ (a := c * δ ^ 2 * e) (b := (1 + c * δ ^ 4) * e)
    (by nlinarith [Nat.mul_le_mul_right (δ ^ 2) hC, Nat.zero_le (e * δ ^ 2)])
    (by nlinarith [Nat.mul_le_mul_right (δ ^ 4) hC, Nat.mul_le_mul_left e four])))
  rw [Nat.cast_pow, pow_mul, pow_mul 2, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (twice.trans_eq (by ring)) e

/-- Remark 23.8 for Theorem 14.1. -/
theorem StepsOutside.faster {G R} {C₀ C p : ℕ} (host : IsHost H c) (short : ShortAnswers ca) (he : ca ≤ e)
    (rooms : ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) β, 2 ≤ δ → 0 < η → η ≤ 1 → bitSize (U, η) ≤ β →
      Rooms R e (U, η) ((approx U η).Out ⊤) ((mStarOver Const.CR k δ η * β) ^ p))
    (h : StepsOutside G cs C₀ C) : ∃ C₁, ∀ C₂ ≥ C₁, FasterApprox (H e R) G cs C₀ C₂ := by
  obtain ⟨l, length⟩ := exists_length_le
  obtain ⟨s, sample⟩ := exists_short_query
  obtain ⟨g, written⟩ := BitsGe.le (α := fun p : ℕ × ℕ => LatData (EN p.1) (Fin p.2) × ℚ)
  obtain ⟨a, texts, times, words, asked⟩ : ∃ a, R.length + G.length ≤ a ∧ C ≤ a ∧ p ≤ a ∧ l ≤ a :=
    ⟨R.length + G.length + C + p + l, by omega⟩
  have exponent : (g + 6) * a ≤ (g + 6) * hostExp c e cs a :=
    Nat.mul_le_mul_left _ ((Nat.le_add_right a 2).trans le_hostExp)
  refine ⟨(g + 6) * hostExp c e cs a + 6 + (l + 1) * (Const.CR + 1) + s, fun C' hC B k δ U η β t h₁ h₂ h₃ hβ one => ?_⟩
  intro m inner
  let x : Input := ⟨k, δ, U, η, Nat.one_le_two_pow, h₁, h₂, h₃⟩
  set m₀ := mStarOver Const.CR k δ η
  have room : x.room ≤ m₀ := mul_pow_le_mStarOver x.ok
  have large : 2 ≤ m₀ := (two_le_room x).trans room
  have power : m₀ ^ (l + 1) ≤ m := mStarOver_pow_le (by omega) h₂ h₃ (by omega)
  have single : m₀ ≤ m := (Nat.le_self_pow l.succ_ne_zero _).trans power
  have two : 2 ≤ β := x.two_le_bits.trans hβ
  have base : β ≤ m₀ * β := Nat.le_mul_of_pos_left _ (by omega)
  have string : bitSize (U, η) ≤ (m₀ * β) ^ (g + 5) := ((Nat.le_succ _).trans_eq (length_bitsOf _)).trans
    ((Nat.mul_le_mul (two.trans base) (((written (k, δ) _).trans (by gcongr)).trans (mul_sq_le two base))).trans_eq
      (pow_succ' ..).symm)
  generalize hβ' : (m₀ * β) ^ (g + 5) = β' at string
  have longer : m₀ * β ≤ β' := hβ' ▸ Nat.le_self_pow (Nat.succ_ne_zero _) _
  have below : β' ≤ m₀ * β' := Nat.le_mul_of_pos_left _ (by omega)
  have left : m₀ ≤ m₀ * β' := Nat.le_mul_of_pos_right _ (by omega)
  have larger : m₀ * β ≤ m * β := Nat.mul_le_mul_right _ single
  have grown (i : ℕ) : (m₀ * β') ^ i ≤ (m₀ * β) ^ ((g + 6) * i) := (Nat.pow_le_pow_left (hβ' ▸ (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (by omega))).trans_eq (pow_succ' ..).symm) i).trans_eq (pow_mul ..).symm
  have lengths : 64 * (m₀ * β') ^ a ≤ (m * β) ^ C' :=
    calc _ ≤ (m * β) ^ 6 * (m * β) ^ ((g + 6) * a) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ m * β) 6)
          ((grown a).trans (Nat.pow_le_pow_left larger _))
      _ ≤ _ := (pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have dim : 2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ (δ * (δ - 1) / 2) ≤ x.room :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      ((Nat.div_le_self ..).trans ((Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans_eq (sq δ).symm)))
  have planes : (approx U η).Asks ⊤ (Sum.elim ⊤ (bitSize · ≤ m₀ ^ l)) := (approx_asks_le x.ok U).mono fun
    | .inl _ => fun _ => trivial
    | .inr q => fun bits => (length k q).trans (Nat.pow_le_pow_left (bits.trans ((queryBits_le x.ok).trans room)) l)
  have up {y i} (le : y ≤ m₀ * β') (hi : i ≤ a) : y ^ i ≤ (m₀ * β') ^ a :=
    (Nat.pow_le_pow_left le i).trans (Nat.pow_le_pow_right (by omega) hi)
  have within : (x.room * β) ^ C ≤ (m₀ * β') ^ a := up ((Nat.mul_le_mul_right _ room).trans (longer.trans below)) times
  obtain ⟨q, brief⟩ := sample k
  replace brief : bitSize q ≤ m := brief.trans ((mul_one _).ge.trans (pow_mul_two_pow_le_mStarOver h₂ h₃ (b := 0)
    (le_trans (by omega) (Nat.le_mul_of_pos_right C' (Nat.pow_pos (by omega)))) (Nat.zero_le _)))
  have hosted := ((h k δ U η β h₁ h₂ h₃ hβ).mono le_rfl within planes.of_top within).host_pow host short he
    (rooms k δ U η β' h₁ h₂ h₃ string) (fun _ => id) inner ((Nat.pow_le_pow_right (by omega) l.le_succ).trans power)
    ⟨dim.trans (room.trans single), le_rfl⟩ ⟨le_trans (by omega) lengths,
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _⟩ (inner q brief).classical
    (Nat.mul_le_mul large (two.trans (base.trans longer))) texts (string.trans below)
    ⟨up le_rfl words, le_rfl, le_rfl, up left asked⟩
  have time : ((m₀ * β' : ℕ) : ℝ≥0∞) ^ hostExp c e cs a ≤ (m₀ * β : ℕ) ^ ((g + 6) * hostExp c e cs a) :=
    mod_cast grown _
  exact mod_cast ((hosted.imp fun _ out => And.imp_right (le_trans · ((Nat.mul_le_mul_left _ (up le_rfl words)).trans
    lengths)) out).mono le_rfl le_rfl (add_le_add_right (mul_le_mul_left time _) _)).printed inner brief
      (two.trans base) larger (by omega) one

/-- A polynomial number of steps for the rank-two algorithm is absorbed. -/
theorem pow_mul_pow_le_pow {m β C j : ℕ} (pos : 0 < β) :
    (((m ^ j : ℕ) : ℝ≥0) * (m * β) ^ C : ℝ≥0∞) ≤ (m * β) ^ (C + j) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul_right (mod_cast Nat.pow_le_pow_left (Nat.le_mul_of_pos_right m pos) j) _

/-- PAPER. Remark 23.8, last sentence, for Theorem 14.1: with a rank-two algorithm `B` that takes polynomially many
steps, the bound has no factor `2^(C log² 2N)`. -/
theorem FasterApprox.poly [Apps] {H F B cs C₀ C k δ} {U : LatData (EN k) (Fin δ)} {η : ℚ} {β j : ℕ}
    (h : FasterApprox H F cs C₀ C) (h₁ : 2 ≤ δ) (h₂ : 0 < η) (h₃ : η ≤ 1) (hβ : bits (U, η) ≤ β) :
    let m := mStarOver C k δ η
    SolvesPlanes B cs k m m (m ^ C) (m ^ j : ℕ) → SolvesBySamples (H F B) cs (U, η)
      (fun o => Approximates C₀ U η o ∧ bitSize o ≤ (m * β) ^ C) m ((m * β) ^ C) ((m * β) ^ (C + j)) := fun inner =>
  (h B k δ U η β (mStarOver C k δ η ^ j : ℕ) h₁ h₂ h₃ hβ (mod_cast Nat.pow_pos (mStarOver_pos h₂)) inner).mono le_rfl
    le_rfl (pow_mul_pow_le_pow (two_pos.trans_le
      ((Input.two_le_bits ⟨k, δ, U, η, Nat.one_le_two_pow, h₁, h₂, h₃⟩).trans hβ)))

end QL.Part3
