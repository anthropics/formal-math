/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sharp.Circuit.Two
import QL.P01.Sharp.Circuit.Bridge
import QL.Lattice.Reduce.Gram.FullRank
import QL.P01.Ideal.Server
public import QL.P01.LongCircuits.Sampler
import QL.P01.Sampler.Sizes
import QL.P01.LongCircuits.Draws
import QL.Algo.Lattice.Routines
public import QL.P01.Sharp.Circuit.Numbers
import QL.Quantum.Stages.Purifies
import QL.Quantum.Staged.Long.Held
import QL.Quantum.Staged.Long.CTrial
public import QL.P01.Ideal.Part1

/-! # Gaussian sampling and short dual vectors (Proposition 38.2, Theorem 38.3 (a), Corollary 38.4) -/

public section

/-! ## The outputs of Proposition 38.2 (b) and Theorem 38.3 (a)

The algorithms call the sampler of Proposition 7.3 only for Gram matrices that vanish modulo `2`. -/

namespace QL.Sharp

open Alg QL.Sampler QL.Pair

section
variable {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ)

/-- A full-rank set in `Λ♯` of norm at most `12 m`, and a basis of `Λ♯` of Gram-Schmidt norm at most `12 m`. -/
structure IsDualBases (p : Matrix (Fin m) (Fin m) ℤ × Matrix (Fin m) (Fin m) ℤ) : Prop where
  short : IsShortDual G p.1 ((12 * m) ^ 2)
  unit : IsUnit p.2.det
  gs : ∀ i, gsSq (rowsGram (ratM G)⁻¹ p.2) i ≤ (12 * m) ^ 2

variable {G X ε}

theorem isDualBases (hG : Matrix.PosDef G) (h : IsShortDual G X ((12 * m) ^ 2)) :
    IsDualBases G (X, basisOfFullRank (ratM G)⁻¹ X) :=
  ⟨h, isUnit_det_basisOfFullRank _ h.det_ne,
    fun i => (gsSq_basisOfFullRank_le hG.map_intCast.inv h.det_ne i).trans
      (by rw [rowsGram_eq]; exact (h.isGsDual hG).short i)⟩

/-- The output has at most `(β + 2)⁴` bits. -/
private theorem sure_dual_small {q : FormQuery} (v : q.Valid) :
    Sure ⊤ (dual q.G q.ε) (leafCount · ≤ (leafCount q + 2) ^ 4) := fun o h => by
  have part : leafCount q.G ≤ leafCount q := (Nat.le_add_right ..).trans (Nat.le_add_left ..)
  change leafCount o ≤ (leafCount q + 2) ^ 4
  grw [← part]
  rcases o with _ | X
  · exact (Nat.le_add_left 2 _).trans (Nat.le_self_pow four_ne_zero _)
  · have := leafCount_short_le_sq v.form (dual_spec.sure v.pos _ h X rfl)
    change 2 + leafCount X ≤ _
    ring_nf at this ⊢
    omega

end

open QL.Regev QL.Ball QL.Decoder

/-! ## Proposition 38.2 (a), and its use in (b) -/

/-- In the rounds of part (b) the Gram matrix of `2 a b` vanishes modulo `2`; so `k = 1`. -/
theorem kForm_round {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {q : Draw} (h : IsRoundDrawBy true G q) : kForm q.G = 1 := by
  obtain ⟨X, -, -, -, rfl⟩ := h
  refine congrArg (· + 1) (?_ : rankTwo _ = 0)
  rw [factorBy_true, Nat.cast_mul]
  exact rankTwo_two_mul_smul (halfFactor G X) G

/-- The algorithm of part (b) calls the circuit only for valid inputs with `k = 1`. -/
theorem asks_dual {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {ε : ℚ} (hm : 1 ≤ m) (hG : Matrix.PosDef G) :
    Asks ⊤ (dual G ε) fun q => q.Valid ∧ kForm q.G = 1 :=
  (dual_spec.asks hm).mono fun _ round => ⟨round.valid hm hG, kForm_round round⟩

/-- PAPER. Table 31.1, caption, second row: the circuit is executed only for forms with `k = 1`. -/
theorem asks_dual_one {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {ε : ℚ} (hm : 1 ≤ m) (hG : Matrix.PosDef G) :
    Asks ⊤ (dual G ε) fun q => kForm q.G = 1 :=
  (asks_dual hm hG).mono fun _ => And.right

theorem T_zero_round {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {q : Draw} (h : IsRoundDrawBy true G q) :
    Iso.T 0 (kForm q.G) q.m 1 ≤ Iso.T 0 1 m 1 := by
  rw [kForm_round h]
  obtain ⟨_, -, -, -, rfl⟩ := h
  rfl

/-- The decoder has the properties of that of Proposition 6.3. Its size is at most `⌈48 m^(3/2)⌉ 𝖲_k'(m + 1, 144 m²)
poly(β) ≤ (k m)^(2 lg m) poly(β)`, by Lemma 37.15 (a). -/
private theorem decoder_spec [Extra] [Extra.Had] [Four.Sixteenth] [Four.Sixteenth.Ok] {Q : QCtx} (hQ : Q.Fine)
    {m β k : Q.par.ι → ℕ} {ε : Q.par.ι → ℚ} (hm : PolyU Q.par m) (hβ : PolyU Q.par β) (hk : PolyU Q.par k)
    (hε : Poly Q.par ε) {G W : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ}
    (hG : Poly Q.all G) (hW : Poly Q.all W) (ht : Poly Q.all t)
    (h : ∀ j, Input (β (Q.π j)) (k (Q.π j)) ((12 * m (Q.π j)) ^ 2) (G j) (W j) (t j)) (pos : ∀ i, 1 ≤ m i)
    (eps : ∀ i, 0 < ε i) (half : ∀ i, leafCount (1 / 2 : ℚ) ≤ β i) (rank : ∀ i, 1 ≤ k i ∧ k i ≤ m i + 1) :
    let D j := decoder (β (Q.π j)) (k (Q.π j)) (ε (Q.π j)) (G j) (W j) (t j)
    CTrial Q (fun i => ⌊Iso.T 0 (k i) (m i) 1⌋₊) (fun _ => 0) D ∧ ∀ j, ∃ μ, (D j).HasLaw μ ∧ ∀ z,
      (some z ∈ μ.support → IsError (G j) (t j) z) ∧
        (IsError (G j) (t j) z → 1 - (ε (Q.π j) : ℝ) ≤ μ.real (some z)) := by
  obtain ⟨row, lists⟩ := prop_listDecoder hQ hm hβ hk hε (.const (1 / 2)) (.twelve_sq hm)
    hG hW ht h eps fun i => ⟨one_half_pos, le_rfl, half i⟩
  have hq : PBd Q.par fun i => 241 * m i ^ 3 := by poly
  have few i : ⌈48 * (m i : ℝ) ^ (3 / 2 : ℝ)⌉₊ ≤ 241 * m i ^ 3 :=
    (listDen_half (pos i)).ge.trans (listDen_le_cube (pos i) (slack_oneBits (pos i) le_rfl).le le_rfl)
  have circ := row.gather ((hq.of_le fun i => (listDen_half (pos i)).trans_le (few i)).mul
    (un_listWidth hm hε (.const (1 / 2)) (.twelve_sq hm)).bd) (fun _ _ => length_of_listTrial)
    fun _ => keepsPlaces_listTrial
  have rad i : radius (1 / 2) ((12 * m i) ^ 2) = 144 * m i ^ 2 := (radius_half (pos i)).trans (by ring)
  simp only [listDen_half (pos _), rad] at circ
  have num i : 1 ≤ k i ∧ k i ≤ 2 * m i ∧ ((144 * m i ^ 2 : ℚ) : ℝ) ≤ (144 : ℕ) * m i ^ 2 :=
    ⟨(rank i).1, by have := rank i; have := pos i; omega, by simp⟩
  have cost i : CostTwo 2 (m i) (k i) (144 * m i ^ 2 : ℚ) (241 * m i ^ 3)
      (⌈48 * (m i : ℝ) ^ (3 / 2 : ℝ)⌉₊ * szNext (k i) (m i) (144 * m i ^ 2) : ℕ) :=
    costTwo_szNext (pos i) (rank i).1 (mod_cast Nat.mul_pos (by norm_num) (Nat.pow_pos (pos i)))
      (mod_cast Nat.mul_le_mul_right _ (few i))
  obtain ⟨-, size⟩ := CTrial.steps_two 2 144 hm.bd hq
    (circ.absorbSpace (.const 0) hq fun i => (few i).trans_eq (mul_one _).symm) num cost
  refine ⟨?_, fun j => ?_⟩
  · simpa only [T_of_pos (rank _).1, pow_zero, mul_one, decoder] using size.compute (.firstError hG.weaken .var)
  obtain ⟨μ, law, list⟩ := (lists j).1
  have coset l hl z hz := (list.subset l hl z hz).1
  refine ⟨_, (law.map _).shown _, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨l, hl, e⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact isError_of_firstError (coset l hl) e
  · refine list.all.trans (.trans ?_ ((PMF.pr_map ..).symm.trans (PMF.pr_singleton ..)).le)
    exact PMF.pr_le_of_support fun l hl all => firstError_eq_some (coset l hl) (h j).form hz ((all z).2 hz.mem_errors)

private theorem leafCount_half_le (β : ℕ) : leafCount (1 / 2 : ℚ) ≤ closeBits β :=
  (by decide +kernel : _ ≤ 24).trans (Nat.le_add_left ..)

private theorem input_draw {q : Draw} {β k : ℕ} (h : q.Valid) (bits : leafCount q ≤ β) (pos : 1 ≤ k)
    (rank : rankTwo q.G ≤ k - 1) (t) :
    Input (closeBits (decBits q.m β q.ε)) k ((12 * q.m) ^ 2) q.G q.X ((q.step β).target t) :=
  ⟨(Ball.Given.input ⟨h.pos, h.form, h.short, h.eps_pos, h.eps_le⟩ (h.input bits t).bits).data, pos, rank⟩

/-- The algorithms `draw q` execute the circuit of part (a), of size and space at most `(k m)^(2 lg m) poly(β)`. -/
structure Draws (draw : ∀ q : Draw, Alg runSig (Fin q.m → ℤ)) : Prop
    extends Sampling Five.drawTrials (fun q => Iso.T 0 (kForm q.G) q.m 1) draw where
  /-- the same bounds, for a caller that holds the number `k` -/
  held : Timed (draws.holding fun q => enc (UnaryNumber.mk (kForm q.1.G))) runAll (fun q => draw q.1)
    (fun q => Iso.T 0 (kForm q.1.G) q.1.m 1) fun q => Iso.T 0 (kForm q.1.G) q.1.m 1

/-- The range of the parameters `ε` and `k`. -/
structure DrawRange (i : Pars UnaryNumber) : Prop where
  eps : 0 < i.p.2
  one_le : 1 ≤ i.p.1.n
  le : i.p.1.n ≤ i.r + 1

/-- The inputs of part (a) for all parameters. -/
abbrev sharpDraws : QCtx := boundedDraws DrawRange fun k y => IntLat.IsDraw y ∧ rankTwo y.G ≤ k.n - 1

private theorem mem_sharpDraws (j : sharpDraws.all.ι) :
    (IntLat.IsDraw (drawAt j) ∧ rankTwo (drawAt j).G ≤ j.1.1.p.1.n - 1) ∧ leafCount (drawAt j) ≤ j.1.1.β := j.2.1.2

theorem valid_sharpDraws (j : sharpDraws.all.ι) : (drawAt j).Valid := (mem_sharpDraws j).1.1.valid j.1.1.one_le

/-- Part (a) of Proposition 38.2: Proposition 7.3 with `(k m)^(2 lg m) poly(β)`, if the rank of the Gram matrix modulo
`2` is at most `k - 1`; the family of all parameters. -/
theorem sharp_samples [Extra] [Extra.Had] [Four.Sixteenth] [Four.Sixteenth.Ok] :
    DrawFamily DrawRange (fun k y => IntLat.IsDraw y ∧ rankTwo y.G ≤ k.n - 1) (fun k => drawDecoding k.n)
      fun i => leadNat i.1.p.1.n i.1.r + 1 := by
  let ok (k : UnaryNumber) y := IntLat.IsDraw y ∧ rankTwo y.G ≤ k.n - 1
  obtain ⟨fine, hm, hβ, further, hε⟩ := bounded_draws DrawRange ok
  have data := poly_drawAt DrawRange ok
  have hk : PolyU sharpDraws.par (·.1.p.1.n) := further
  have bits (j : sharpDraws.all.ι) := (mem_sharpDraws j).2
  have input (j : sharpDraws.all.ι) := input_draw (valid_sharpDraws j) (bits j) j.1.2.one_le (mem_sharpDraws j).1.2
  refine (polys_drawSteps DrawRange ok).samples fine (fun j => (valid_sharpDraws j).step (bits j))
    (poly_leadNat hk.toPoly hm.toPoly).nat_succ (data.fst.mk data.snd.snd.fst) (fun _ => Nat.zero_le _)
    (good := fun j => (drawAt j).Finds _) (fun cosets known target => ?_) fun j D finds =>
      ((valid_sharpDraws j).step (bits j)).toInput.samples ((valid_sharpDraws j).rare (bits j) D finds)
  obtain ⟨circuit, laws⟩ := decoder_spec cosets hm (un_decBits hm hβ hε).un_closeBits hk
    ((hε.rat_pow (.const (UnaryNumber.mk 2))).rat_div (.const (2 ^ 4))) known.fst known.snd target
    (fun p => input p.1.1 p.2.1) (·.1.one_le) (fun i => div_pos (pow_pos i.2.eps 2) (pow_pos two_pos 4))
    (fun _ => leafCount_half_le _) fun i => ⟨i.2.one_le, i.2.le⟩
  exact ⟨circuit.absorb ((hk.bd.mul hm.bd).pow 2) fun i =>
    (floor_T_le i.2.one_le i.1.one_le).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)),
    fun p => (laws p).imp fun _ h => h.imp_right fun found z => (found z).2⟩

theorem leafCount_un_le {q : Draw} {β k : ℕ} (bits : leafCount q ≤ β) (le : k ≤ q.m + 1) :
    leafCount (UnaryNumber.mk k) ≤ 5 * β := by
  have := q.rank_le
  have := q.leafCount_data_le.2
  have : leafCount (UnaryNumber.mk k) = k + 1 := by simp [leafCount]
  have : 0 < leafCount q.ε := BinaryTree.size_pos _
  omega

/-- The algorithm that executes the circuit; `k - 1` is the rank of the Gram matrix modulo `2`. -/
theorem exists_draws : ∃ draw, Draws draw := by
  obtain ⟨draw, samples, held⟩ := sharp_samples.exists_sampling (k := fun q => UnaryNumber.mk (kForm q.G))
    (size := fun q => Iso.T 0 (kForm q.G) q.m 1) (un_kForm rank_draws (Sampler.Draw.poly_G poly_draws))
    (fun _ => leafCount_un_le le_rfl kForm_le) (fun q => ⟨q.2.eps_pos, Nat.succ_pos _, kForm_le⟩)
    (fun _ v => ⟨v.isDraw, le_rfl⟩) (.const 3) fun q => by
      have := leadNat_le (k := kForm q.1.G) (m := q.1.m) (Nat.succ_pos _)
      have := one_le_T_zero (k := kForm q.1.G) (m := q.1.m)
      push_cast
      linarith
  exact ⟨draw, samples, held⟩

/-! ## Parts (b) and (c) -/

namespace Draws

variable {draw : ∀ q : Draw, Alg runSig (Fin q.m → ℤ)} (h : Draws draw)
include h

/-- The bound holds for every `k` such that the rank of the Gram matrix modulo `2` is at most `k - 1`. -/
theorem served_of_le {k : Draw → ℕ} : Served (S := drawSig) (fun q => q.Valid ∧ rankTwo q.G + 1 ≤ k q) drawAns draw
    (fun q => Iso.T 0 (k q) q.m 1) fun q => Iso.T 0 (k q) q.m 1 :=
  h.served.mono (fun _ => And.left) (fun c => ⟨c, fun _ _ _ => id⟩) (fun _ v => T_zero_mono v.2)
    fun _ v => T_zero_mono v.2

/-- Part (b) of Proposition 38.2: Proposition 7.5 with `m^(2 lg m) poly(β)`. -/
theorem solves_dual : dualTask.Solves (fun q => tick.bind fun _ => (dual q.G q.ε).subst draw) (fun q => Iso.T 0 1 q.m 1)
    fun q => Iso.T 0 1 q.m 1 :=
  have hq : Poly (.asked dualSig dualTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  have timed := h.timed_dualBy (FormQuery.polyU_m hq) (FormQuery.poly_G hq) (·.2.pos) (·.2.form)
    (fun _ _ => T_zero_round) (FormQuery.poly_ε hq)
  have short := timed.feas.resize_sure (.of_le (by poly) fun _ _ h => h) fun q =>
    h.refinesTop.sure_subst (sure_dual_small q.2)
  .of_subst h.refinesTop ⟨fun _ v => dual_spec.sure v.pos,
      fun _ v => (prob_mono fun _ _ => not_not.1).trans (dual_spec.prob v.pos v.form v.eps.1 v.eps.2)⟩
    (fun _ v => (asks_dual v.pos v.form).mono fun _ => And.left) { timed with feas := short }
    fun _ v => v.eps.lt_one

/-- Part (c) of Proposition 38.2: Proposition 30.1 with `m^(2 lg m) poly(β)`, if `k = 1`. -/
theorem sharp_shape :
    StandsFor (S := NumberFields.shapeSig) runLaws.ans runLaws (fun q => tick.bind fun _ => q.alg.subst draw)
    NumberFields.shapeTask.ans
      NumberFields.shapeTask.laws NumberFields.shapeTask.Valid ∧
    Served (S := NumberFields.shapeSig) (fun q => q.Valid ∧ rankTwo q.G = 0) NumberFields.shapeTask.small
      (fun q => tick.bind fun _ => q.alg.subst draw) (fun q => Iso.T 0 1 q.m 1) fun q => Iso.T 0 1 q.m 1 :=
  have size (q : NumberFields.ShapeQuery) (even : q.Valid ∧ rankTwo q.G = 0) :
      Iso.T 0 (kForm q.draw.G) q.draw.m 1 ≤ Iso.T 0 1 q.m 1 := T_zero_mono (Nat.succ_le_succ even.2.le)
  ⟨(NumberFields.solves_shape h.toDraws).refines,
    (NumberFields.solves_shape h.toDraws).served.mono (fun _ => And.left) (fun c => ⟨c, fun _ _ _ => id⟩) size size⟩

end Draws

/-! ## Theorem 38.3 (a), Corollary 38.4 -/

/-- A classical computation in polynomial time. -/
private theorem timed_of_brisk {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (β i)}
    {M W : Γ.ι → ℝ} (h : Brisk Γ (fun _ => runLaws.ans) t) (silent : ∀ i, (t i).Asks runLaws.ans fun _ => False) :
    Timed Γ runLaws t M W :=
  have ⟨_, bound, events⟩ := h.events
  ⟨h.feas, ⟨_, bound, fun i => (events_mono fun _ _ => id).trans (events i)⟩, _, .const 0, _, .const 0,
    fun i => (silent i).mono nofun⟩

section
variable {t : ∀ q, Alg runSig (dualSig.Answer q)}
  (h : dualTask.Solves t (fun q => Iso.T 0 1 q.m 1) fun q => Iso.T 0 1 q.m 1)
  {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} (hm : PolyU Γ m) (hG : Poly Γ G)
  (pos : ∀ i, 1 ≤ m i) (form : ∀ i, Matrix.PosDef (G i))
include h hm hG pos form

/-- Part (a) of Theorem 38.3: a Las Vegas algorithm; `t` is that of Proposition 38.2 (b). -/
theorem two_dual :
    Timed Γ runLaws (fun i => (dualBases (G i)).subst t) (fun i => Iso.T 0 1 (m i) 1) (fun i => Iso.T 0 1 (m i) 1) ∧
      ∀ i, ((dualBases (G i)).subst t).Sure runLaws.ans (IsDualBases (G i)) := by
  have valid i : dualTask.Valid ⟨m i, G i, 1 / 2⟩ := ⟨pos i, form i, one_half_pos, le_rfl⟩
  have once := h.served.call (q := fun i => ⟨m i, G i, 1 / 2⟩) (FormQuery.poly_of hm hG (.const (1 / 2))) valid
  have half i : (t ⟨m i, G i, 1 / 2⟩).prob runLaws (· = none) ≤ 1 / 2 :=
    (prob_mono fun _ _ => not_not.2).trans ((h.implements.prob _ (valid i)).trans_eq
      (by simp [dualTask, ENNReal.ofReal_inv_of_pos]))
  have short i : (retry (t ⟨m i, G i, 1 / 2⟩)).Sure runLaws.ans fun X => IsShortDual (G i) X ((12 * m i) ^ 2) :=
    .retry fun X o => h.implements.sure _ (valid i) _ o X rfl
  have unfolded i : (dualBases (G i)).subst t = (retry (t ⟨m i, G i, 1 / 2⟩)).bind fun X =>
      (Alg.step [38, 3, 0] (ratM (G i))⁻¹).bind fun H => (basisOfFullRankText H X).bind fun V =>
        .step [38, 3, 1] (X, V) :=
    congrArg (Alg.bind _) (funext fun _ => congrArg (Alg.bind _)
      (funext fun _ => congrArg (Alg.bind · _) subst_basisOfFullRankText))
  simp only [unfolded]
  refine ⟨(once.mean.retry half).bind (fun _ _ => id)
    (.bind (fun _ _ => id) (.step _ hG.matrix_intCast.matrix_inv.weaken)
      (.bind (fun _ _ => id) (timed_of_brisk ?_ ?_) (.step _ ?_))),
    fun i => (short i).bind fun _ hX => .step_bind
      (sure_basisOfFullRankText.bind fun _ e => .step (e ▸ isDualBases (form i) hX))⟩
  · exact feas_basisOfFullRankText .var Poly.var.weaken (fun p => Alg.out_step.1 p.2.2 ▸ (form p.1.1).map_intCast.inv)
      fun p => (short p.1.1 _ p.1.2.2).det_ne
  · exact fun _ => .none
  · poly

/-- Part (a) of Corollary 38.4. -/
theorem sampler_prep :
    Timed Γ runLaws (fun i => (prepare (G i)).subst t) (fun i => Iso.T 0 1 (m i) 1) (fun i => Iso.T 0 1 (m i) 1) ∧
      ∀ i, ((prepare (G i)).subst t).Sure runLaws.ans fun X => IsShortDual (G i) X ((12 * m i) ^ 2) :=
  have ⟨timed, sure⟩ := two_dual h hm hG pos form
  ⟨timed.bind (fun _ _ => id) (.step _ Poly.var.fst), fun i => (sure i).bind fun _ hp => .step hp.short⟩

end

/-- Proof of Corollary 38.4 (b): Theorem 38.3 (c) applies to `2 b`, `(χ_i/2)`, `Σ/2`, `c/2`, `R₁ = 12 m`
and `τ = 0`; the distribution is the same, and the size is `m^(2 lg m) poly(m)`. -/
theorem sampler_sample {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {Sg : Matrix (Fin m) (Fin m) ℚ} {c : Fin m → ℚ} {ε : ℚ}
    (pos : 1 ≤ m) (form : Matrix.PosDef G) (short : IsShortDual G X ((12 * m) ^ 2)) (eps : SmallEps ε)
    (posDef : (ratM G * Sg).PosDef) (width : HalfCond (Sg.map (↑)) ε) :
    Iso.IsSharpInput (kForm ((2 : ℤ) • G)) 0 ((12 * m) ^ 2) ε
      (.of ((2 : ℤ) • G) X ((1 / 2 : ℚ) • Sg) ((1 / 2 : ℚ) • c)) ∧
    gaussInts ((2 : ℤ) • G) ((1 / 2 : ℚ) • Sg) ((1 / 2 : ℚ) • c) = gaussInts G Sg c ∧
    leadAt (kForm ((2 : ℤ) • G)) m (Iso.bigR m 0 ((12 * m) ^ 2)) ≤ ((m + 2) ^ 24 : ℕ) * Iso.T 0 1 m 1 :=
  ⟨(isDualInput_double pos form short eps).isSharpInput ⟨le_rfl, one_half_pos.le⟩
      ⟨posDef_double posDef, traceCond_half_iff.2 width⟩, gaussInts_double form posDef,
    by rw [kForm_two_smul]; exact leadAt_bigR_zero_le pos le_rfl (Nat.le_add_left ..)⟩

end QL.Sharp
