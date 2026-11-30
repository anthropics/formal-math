/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Sizes.Approx
public import QL.Close.Vegas.Solves
import QL.P01.Oracle.Coins
import QL.P01.Boot.Params
import QL.P01.Counts.Sizes.RankOne
import QL.Num.Logs.Basic

/-! # Bit lengths, numbers of steps and dimensions for Approx (Proposition D.4); Theorem 17.16

`Feas` says that one program carries out the text with polynomially many steps between two events (calls and rounds of
loops), so that all objects that it computes are small, and that the queries and the recorded values are small. Step 1
of the proof is in `Elementary/Numbers` and this folder. Steps 2 and 3 are in `Steps` and this folder: the rules of
`Feas` are applied along each algorithm, and the states of its loops are small.
In Step 4 the rule (Wald) for loops is applied from the innermost ones (`rounding_wp`, `sketch_wp`, `descentStep_wp`)
to Approx (`approx_events`); it counts events, each of which takes at most `X^C` steps by (a). -/

public section

namespace QL.Approx

open Alg Boot Real

/-! ## The algorithm Approx with a rank-two oracle (Theorem 17.16) -/

/-- An input `(U, η)` of Approx. -/
structure Input : Type where
  /-- `N = 2^k` -/
  k : ℕ
  /-- the rank -/
  δ : ℕ
  U : LatData (EN k) (Fin δ)
  η : ℚ
  ok : ParOk (2 ^ k, δ, η)

theorem Input.two_le_bits (x : Input) : 2 ≤ bits (x.U, x.η) := (two_le_bits_rat x.η).trans (Nat.le_add_left ..)

/-- Proof of D.4, Step 1, first item: `δ`, `N` and `log (1/η)` are at most `β`. -/
theorem Input.le_bits (x : Input) :
    x.δ ≤ bits (x.U, x.η) ∧ 2 ^ x.k ≤ bits (x.U, x.η) ∧ log (1 / x.η) ≤ bits (x.U, x.η) := by
  have hη : 0 < x.η := mod_cast x.ok.cast_pos
  obtain ⟨rank, degree, -⟩ := x.U.le_bits (two_pos.trans_le x.ok.two_le)
  refine ⟨rank.trans (Nat.le_add_right ..), degree.trans (Nat.le_add_right ..), ?_⟩
  have den : x.η.den ≤ 2 ^ bits (x.U, x.η) :=
    (Nat.size_le.1 ((Nat.le_add_left ..).trans (Nat.le_add_left _ (bits x.U)))).le
  have inv : 1 / x.η ≤ x.η.den := by
    rw [div_le_iff₀ hη, x.η.den_mul_eq_num]; exact_mod_cast Rat.num_pos.2 hη
  logs

/-- Theorem 17.16, Step 2: A₀ ≤ β^C for an input of β bits. -/
theorem exists_startOf_le : ∃ᵈ C : ℕ, ∀ [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (x : Input),
    (startOf x.U (x.U.lat.denScale x.U.T) : ℝ) ≤ (bits (x.U, x.η) : ℝ) ^ C := by
  have input : Poly (.ofBits fun x : Input => (x.U, x.η)) fun x => (x.U, x.η) := Ctx.Has.self.poly
  have hU := input.fst
  obtain ⟨n, hn, h⟩ := PBdR.startRange (hU.lat_degree fun x => two_pos.trans_le x.ok.two_le) hU.lat_rank hU
  obtain ⟨d, hd⟩ := hn.exists_le_pow Input.two_le_bits
  exact ⟨d, fun x => (near_startOf ..).le_four.trans ((le_abs_self _).trans ((h x).trans (mod_cast hd x)))⟩

section Relaxation

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (η : ℚ)

/-- PAPER. For Theorem 17.16: the position `stagesAt` of Approx is the loop of the first stages, at the states (𝒲, A, 𝒞)
with A > A_* that the outer iterations reach from the initial one. -/
theorem part_stagesAt [Part3.Apps] [Pow2Rule] {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (η : ℚ) {ans u} :
    (approx U η).Part ans stagesAt u ↔
      let D := DOf (2 ^ k) δ η; let M := MOf (2 ^ k) δ η
      ∃ b, (Test.scale U U.T).Out ans b ∧ ∃ a, (slackText U b).Out ans a ∧ ∃ O, (ones U η D).inl.Out ans O ∧
        ∃ C₀, (initText U D b (scaleOf (2 ^ k) a.1 a.2)).Out ans C₀ ∧
          ∃ W A C, Alg.Reach ans (fun s => (outerRound M η O s).subst (calls U η)) (ends U, a.2, C₀) (W, A, C) ∧
            η / (4 * tau δ) < A ∧ u = ⟨_, (loop (stageRound M O C A) W).inl.subst (calls U η)⟩ := by
  refine part_step.trans <| exists_congr fun b => and_congr_right fun _ => exists_congr fun a =>
    and_congr_right fun _ => exists_congr fun O => and_congr_right fun _ => exists_congr fun C₀ =>
      and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨W, A, C⟩, r, h⟩
    replace h := part_step.1 h
    dsimp only at h
    split_ifs at h with hA
    exacts [⟨W, A, C, r, of_decide_eq_true hA, h⟩, h.elim]
  · rintro ⟨W, A, C, r, hA, rfl⟩
    refine ⟨_, r, part_step.2 ?_⟩
    dsimp only
    rw [ite_eq_left (decide_eq_true hA)]; rfl

/-- A count for part 2 is a count for Approx. -/
private theorem counts_approx [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (h : ParOk (2 ^ k, δ, η)) {m n} :
    let D := DOf (2 ^ k) δ η; let b := U.lat.denScale U.T; let A := startOf U b; let C := initTab U D b (boundOf U A)
    (∀ O, (modelOf U h).Inv O C (ends U) A →
      ((cycles (MOf (2 ^ k) δ η) η O C (ends U) A).subst (calls U η)).Counts ⊤ (stagesInCycles, m) n 0) →
    (approx U η).Counts ⊤ (stagesAt, m) n 0 := fun part =>
  .step <| .rest fun _ scale => ((Test.plain_scale ..).out ..).1 scale ▸
    .rest fun _ slack => ((plain_slackText ..).out ..).1 slack ▸ .rest fun O hO => .rest fun _ o =>
    ((plain_initText ..).out ..).1 o ▸ .first (g' := 0)
      (part O (inv_approx U h (Sure.inl (ones_sure U h) O hO)).1) fun _ _ _ _ => le_rfl

/-- Theorem 17.16. For every sampling oracle and every rank-two oracle (answers in `⊤`): every output is as in (a) to
(c) of Theorem 14.1 and satisfies (17.5); every execution, terminating or not, has at most C δ² log(2β/η) outer
iterations, for an input of at most β bits (Definition C.2), and at most δ - 1 executions of the first stage that return
saturated submodules; and D satisfies (16.4). -/
theorem relaxation : ∃ᵈ C : ℕ, ∀ [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (k δ : ℕ) (U : LatData (EN k) (Fin δ))
    (η : ℚ), ParOk (2 ^ k, δ, η) →
    ((approx U η).Sure ⊤ fun o => Part3.Approximates Const.CR U η o ∧
      log o.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2) ∧
    (∀ l o, (approx U η).Logs ⊤ l o →
      (∀ β : ℕ, bits (U, η) ≤ β → l.count (stagesAt, .enter) ≤ C * δ ^ 2 * log (2 * β / η)) ∧
      l.count (stagesAt, .again) ≤ δ - 1) ∧
    log (DOf (2 ^ k) δ η) ≤ (Const.CM + 3) * (log (2 * (2 ^ k : ℕ)) + δ ^ 2 + log (1 / η)) := by
  obtain ⟨C, hC⟩ := exists_startOf_le
  refine ⟨C + 3, fun k δ U η h => ⟨approx_sure U h, fun l o hl => ⟨fun β hβ => ?_, ?_⟩, log_DOf_le h⟩⟩
  · have hβ : (bits (U, η) : ℝ) ≤ β := by exact_mod_cast hβ
    have count := (counts_approx U η h fun _ I => I.counts_enter Const.boot_good (calls_sure U h)).le hl
    have rank_le : (δ : ℝ) ≤ β := le_trans (mod_cast (Input.le_bits ⟨k, δ, U, η, h⟩).1) hβ
    have one_le : (1 : ℝ) ≤ startOf U (U.lat.denScale U.T) := (le_max_left _ _).trans (near_startOf U _).le
    have start_le : (startOf U (U.lat.denScale U.T) : ℝ) ≤ β ^ C :=
      (hC ⟨k, δ, U, η, h⟩).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hβ C)
    refine (Nat.cast_le.2 count).trans ((Setting.left_le_of_pow rank_le one_le start_le).trans_eq ?_)
    push_cast
    rfl
  · exact (counts_approx U η h fun _ I => I.counts_again Const.boot_good (calls_sure U h)).le hl

end Relaxation

/-! ## The bounds -/

theorem thetaOf_le_DOf [Part3.Apps] {N δ : ℕ} {η : ℚ} (h : ParOk (N, δ, η)) :
    thetaOf N δ (DOf N δ η) ≤ DOf N δ η :=
  (thetaOf_le h).trans (MOf_le h)

section
variable {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {η : Γ.ι → ℚ}
  (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hU : Poly Γ U) (hη : Poly Γ η)
  (ok : ∀ i, ParOk (2 ^ k i, δ i, η i)) (hX : PBd Γ fun i => (2 * DOf (2 ^ k i) (δ i) (η i) + 1) ^ δ i ^ 2)
include hk hδ hU hX

/-- Proof of D.4, Step 4: the bound of Proposition 17.14 for `Ω_in - Ω_sum` (`Model.DescIn`) is at most `X^C`. -/
theorem pbdR_gap : PBdR Γ fun i =>
    startOf (U i) ((U i).lat.denScale (U i).T) + (setting (ok i)).c 2 + (setting (ok i)).cQ + 2 := by
  have hA := PBdR.startOf hk hδ hU
  have hc : PBdR Γ fun i => (setting (ok i)).c 2 := .cErr hk.bd (fun i => (ok i).1) hδ.bd (.const 2)
  have hQ : PBdR Γ fun i => (setting (ok i)).cQ := .cQ ok hX fun i => (par_for (ok i)).theta
  poly

include hη ok in
open Shape in
/-- The rounds of the LLL algorithm in (Rank one). -/
theorem exists_seedRounds : ∃ R, PBd Γ R ∧ ∀ i l, 1 ≤ l → l ≤ DOf (2 ^ k i) (δ i) (η i) →
    ((U i).weyl (l • ω (δ i) (δ i))).seedRounds ≤ R i := by
  have hD := PolyU.num_DOf hk hδ hη ok hX
  let Δ := Γ.ext (fun _ => ℕ) fun i l => 1 ≤ l ∧ l ≤ DOf (2 ^ k i) (δ i) (η i)
  have cols (p : Δ.ι) : (p.2.1 • ω (δ p.1) (δ p.1)).cols = p.2.1 := by
    rw [cols_smul, cols_ω (two_pos.trans_le (ok _).two_le) le_rfl, mul_one]
  have shape : Poly Δ fun p => p.2.1 • ω _ (δ p.1) := Poly.var.shape_smul (.shape_ω hδ.weaken hδ.toPoly.weaken)
  have flags : Flags Δ fun p => p.2.1 • ω _ (δ p.1) :=
    .of_room (shape.resize_small (.shape hδ.bd.weaken hD.toPoly.weaken) fun p => (cols p).trans_le p.2.2.2)
      (roomy ok hX).weaken fun p => (cols p).trans_le (p.2.2.2.trans (Nat.le_mul_of_pos_left _ two_pos))
  have powers := small_tpow (Γ := Δ) hk.weaken hU.weaken (fun p => ok p.1) hX.weaken .var flags.enum fun p => p.2.2
  obtain ⟨R, hR, le⟩ := (PBd.seedRounds hk.weaken flags.enum (flags.weyl hk.weaken hU.weaken) powers).of_ext
    ((Small.nat_le hD.toPoly).mono fun _ _ => And.right)
  exact ⟨R, hR, fun i l one top => le i l ⟨one, top⟩⟩

include hη ok in
/-- Proof of D.4, Step 4: the expected number of events (calls and rounds of loops) is at most `X^C`, by the numbers of
iterations in Theorem 17.16. -/
theorem pbd_events :
    ∃ K, PBd Γ K ∧ ∀ i, (approx (U i) (η i)).events (gaussTwo (RankTwo.a0 (2 ^ k i))) ≤ K i := by
  have hD := PolyU.num_DOf hk hδ hη ok hX
  have level : PBd Γ k := hk.bd.of_le fun _ => Nat.lt_two_pow_self.le
  obtain ⟨C, counts⟩ := relaxation
  have β := (hU.mk hη).bits_bd
  have error : PLog Γ fun i => 1 / η i := (PBdR.natCast β).of_mem_Icc fun i =>
    ⟨Real.log_nonneg (one_le_one_div (ok i).cast_pos (ok i).cast_le_one),
      (Input.le_bits ⟨k i, δ i, U i, η i, ok i⟩).2.2⟩
  have logarithm := ((PLog.ofNat 2).mul (PLog.of_bd β)).mul error
  obtain ⟨n, outer, le_n⟩ := ((PBdR.natCast (.const C)).mul ((PBdR.natCast hδ.bd).pow 2)).mul logarithm
  have shapes := hX.of_le fun i => length_list_le.2
  have rank : PBd Γ fun i => (1 + DOf (2 ^ k i) (δ i) (η i)) ^ (δ i * (δ i - 1) / 2) := hX.of_le fun i =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.div_le_self ..).trans (sq (δ i) ▸ Nat.mul_le_mul_left _ (Nat.sub_le ..))))
  have rounds := (PolyU.numRounds (Descent.Par.poly_Θ (Poly.num_par hk hδ hη ok))
    (n := fun i => (1 + DOf (2 ^ k i) (δ i) (η i)) ^ (δ i * (δ i - 1) / 2)) (by poly)).bd
  obtain ⟨gap, hgap, le⟩ := pbdR_gap hk hδ hU ok hX
  have loops i := have ⟨_, loops, _⟩ := counts _ _ (U i) _ (ok i); loops
  have enter i : (approx (U i) (η i)).Counts ⊤ (stagesAt, .enter) (n i) 0 := fun l o hl => by
    have count := (loops i l o hl).1 _ le_rfl
    rw [div_eq_mul_one_div] at count
    cases o <;> exact_mod_cast count.trans ((le_abs_self _).trans (le_n i))
  have again i : (approx (U i) (η i)).Counts ⊤ (stagesAt, .again) (δ i - 1) 0 := fun l o hl => by
    cases o <;> exact (loops i l _ hl).2
  obtain ⟨R, hR, reductions⟩ := exists_seedRounds hk hδ hU hη ok hX
  have events i := approx_events (U i) (ok i) rfl rfl rfl (reductions i) (enter i) (again i)
  have steps i := (ENNReal.ofReal_le_natCast (n := gap i + 2)).2 (show 4 + startOf (U i) ((U i).lat.denScale (U i).T) +
    (setting (ok i)).c 2 + (setting (ok i)).cQ ≤ (gap i + 2 : ℕ) by push_cast; linarith [(abs_le.1 (le i)).2])
  set D := fun i => DOf (2 ^ k i) (δ i) (η i)
  set r := fun i => (1 + D i) ^ (δ i * (δ i - 1) / 2)
  refine ⟨fun i => 1 + D i * (2 + R i + 7 * k i) + (n i + 1) *
    (((δ i - 1 : ℕ) + 1) * (2 + δ i * (2 + D i)) + 2 + D i * (2 + (D i + 1) ^ δ i)) * (2 + (gap i + 2) *
      ((6 + 3 * (Descent.numRounds (par (k i) (δ i) (η i)).Θ (r i) + 2) + 3 * (D i + 1) ^ δ i + 32 * r i) * 2)),
    by poly, fun i => (events i).trans ?_⟩
  grw [steps i]
  exact_mod_cast le_rfl

end

/-- The number `N (2 D + 1)^(δ²)`; the number `X` of Proposition D.4 is its product with `β`. -/
noncomputable abbrev Input.room (x : Input) : ℕ := 2 ^ x.k * (2 * DOf (2 ^ x.k) x.δ x.η + 1) ^ x.δ ^ 2

/-- The inputs of Approx; bounds are polynomials in `X` and in the bit length `β` of Definition C.2. -/
@[expose, reducible] noncomputable def printedInputs (X : Input → ℕ) : Ctx :=
  .two Input (fun x => enc (x.U, x.η)) X fun x => bits (x.U, x.η)

section
variable {X : Input → ℕ}

theorem pbd_printed : PBd (printedInputs X) X := .one_of_two

theorem poly_printed : Poly (printedInputs X) fun x => (x.U, x.η) := Ctx.Has.poly ⟨.inp, .two_of_two⟩

theorem un_degree : PolyU (printedInputs X) fun x => 2 ^ x.k :=
  (poly_printed.fst.lat_degree fun x => two_pos.trans_le x.ok.two_le).resize_small (.un .two_of_two)
    fun x => x.le_bits.2.1

theorem un_rank : PolyU (printedInputs X) Input.δ :=
  poly_printed.fst.lat_rank.resize_small (.un .two_of_two) fun x => x.le_bits.1

end

theorem pbd_room : PBd (printedInputs Input.room) fun x => (2 * DOf (2 ^ x.k) x.δ x.η + 1) ^ x.δ ^ 2 :=
  pbd_printed.of_le fun _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- Proof of Proposition D.4, Steps 2 and 3: between two events the program takes at most `X^C` steps, and the values of
all lines, the queries and the output have at most `X^C` bits. -/
theorem sizes_bits (cs ca : ℕ) :
    Feas (printedInputs Input.room) (fun x => twoAns cs ca (RankTwo.a0 (2 ^ x.k))) fun x => approx x.U x.η :=
  .approx un_degree un_rank poly_printed.fst poly_printed.snd Input.ok pbd_room

section Statement

variable {k δ : ℕ}

/-- The oracles whose answers are in `twoAns`; expectations are bounded if the sampling oracle is Gaussian and the
rank-two oracle is correct. -/
@[expose, reducible] noncomputable def _root_.QL.twoOracles (cs ca : ℕ) (a₀ : ℚ) : Oracles (Two (EN k)) :=
  { (gaussian cs).add (correct a₀) with
    ans := twoAns cs ca a₀
    le := fun q a h => twoAns_of_correct q a (((gaussian cs).add (correct a₀)).le q a h) }

/-- The assertions of Proposition D.4 for the program `c` that carries out Approx and the input `(U, η)`. The number
`X` of the paper is `X₀ β`. Its exponent is `h` for what the program records and for the answers; for the
steps, the calls (in both encodings), the output and the cells in use, `e` holds the exponents of `X₀` and of `β`. The
paper takes one constant `C` for them. The answers in `twoAns` include those of all sampling oracles and all correct
rank-two oracles. -/
structure SizeBounds (cs ca : ℕ) (c : BinaryTree) (U : LatData (EN k) (Fin δ)) (η : ℚ) (X₀ β h : ℕ) (e : Expo (ℕ × ℕ)) :
    Prop where
  /-- (a): values and cells in use. The program carries out Approx; the values that the lines of the algorithms give,
  the output, the inputs of the calls and the answers have at most `X^C` bits. -/
  bits : Thrifty (twoAns cs ca (RankTwo.a0 (2 ^ k))) c (enc (U, η)) (approx U η) (powers X₀ β e.space) ∧
    (approx U η).Notes (twoAns cs ca (RankTwo.a0 (2 ^ k))) (·.size ≤ (X₀ * β) ^ h) ∧
    (approx U η).Sure (twoAns cs ca (RankTwo.a0 (2 ^ k))) (leafCount · ≤ powers X₀ β e.out) ∧
    (approx U η).Asks (twoAns cs ca (RankTwo.a0 (2 ^ k))) fun q =>
      (InterfaceCode.q q).size ≤ powers X₀ β e.calls ∧ ∀ a, twoAns cs ca (RankTwo.a0 (2 ^ k)) q a →
        leafCount a ≤ (X₀ * β) ^ h
  /-- (b); the dimensions are those of `approx_asks` -/
  calls : (approx U η).Asks (twoAns cs ca (RankTwo.a0 (2 ^ k))) fun q => ∀ I : SamplingInstance, q = .inl (.inl I) →
    I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ 2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ (δ * (δ - 1) / 2) ∧
      leafCount I ≤ powers X₀ β e.calls ∧ HasBits.bits (I.b, I.S, I.c) ≤ powers X₀ β e.bits
  /-- (c) -/
  steps : Solves (twoOracles cs ca (RankTwo.a0 (2 ^ k))) c (enc (U, η)) (approx U η)
    (Part3.Approximates Const.CR U η) (powers X₀ β e.steps)

/-- The assertions of Proposition D.4 remain true if `β` and the constants are increased. -/
theorem SizeBounds.mono {cs ca X β β' h h' : ℕ} {e e' : Expo (ℕ × ℕ)} {c : BinaryTree} {U : LatData (EN k) (Fin δ)}
    {η : ℚ} (b : SizeBounds cs ca c U η X β h e) (hX : 0 < X) (pos : 0 < β') (hβ : β ≤ β') (hh : h ≤ h')
    (he : e ≤ e') : SizeBounds cs ca c U η X β' h' e' :=
  have held : (X * β) ^ h ≤ (X * β') ^ h' := by gcongr; exact Nat.mul_pos hX pos
  have pow {p p' : ℕ × ℕ} := powers_mono (p := p) (p' := p') hX pos le_rfl hβ
  have ⟨sim, notes, out, asks⟩ := b.bits
  ⟨⟨sim.mono (pow he.2.2.2.1), notes.mono fun _ le => le.trans held,
      out.mono fun _ le => le.trans (pow he.2.2.1),
      asks.mono fun _ le => ⟨le.1.trans (pow he.2.1), fun a o => (le.2 a o).trans held⟩⟩,
    b.calls.mono fun _ call I o => have ⟨valid, pos, dim, short, short'⟩ := call I o
      ⟨valid, pos, dim, short.trans (pow he.2.1), short'.trans (pow he.2.2.2.2)⟩,
    b.steps.mono (Nat.cast_le.2 (pow he.1))⟩

theorem inj_two : InterfaceCode.Inj (Two (EN k)) :=
  have := inj_base
  have : InterfaceCode.Inj (planeSig (EN k)) := ⟨fun _ _ h => Enc.Injective.inj h⟩
  inferInstanceAs (InterfaceCode.Inj (SamplingAndCoins ⊞ planeSig (EN k)))

private theorem answers (cs ca : ℕ) {X K} (hK : PBd (printedInputs X) K) : ∃ m, PBd (printedInputs X) m ∧
    ∀ x (q : (Two (EN x.k)).Query), (InterfaceCode.q q).size ≤ K x →
      ∀ a, twoAns cs ca (RankTwo.a0 (2 ^ x.k)) q a → leafCount a ≤ m x := by
  obtain ⟨_, base, short⟩ := exists_answers cs hK
  obtain ⟨_, plane, answer⟩ := Small.planeAns (ca := ca)
    (Γ := (printedInputs X).ext (fun x => RankTwo.Query (EN x.k)) fun x q => leafCount q ≤ K x)
    un_degree.weaken .var (Poly.num_a0 un_degree.toPoly fun _ => Nat.one_le_two_pow).weaken
  obtain ⟨_, plane, le⟩ := plane.of_ext (.of_le hK fun _ _ => id)
  refine ⟨_, base.max plane, fun x => ?_⟩
  rintro (q | q) h a ha
  · exact le_max_of_le_left (short x q ((Nat.le_add_left ..).trans h) a ha)
  · exact le_max_of_le_right ((answer ⟨x, q, (Nat.le_add_left ..).trans h⟩ a ha).trans (le ..))

/-- `D ≥ 2^(C_M)`, as `D ≥ M ≥ e^(C_M)`. -/
private theorem two_pow_le_DOf {N δ : ℕ} {η : ℚ} (h : ParOk (N, δ, η)) : 2 ^ Const.CM ≤ DOf N δ η := by
  have one_le : 1 ≤ Boot.bigL N δ η := le_trans (by linarith [(setting h).four_le_sq]) (setting h).sq_le_bigL
  logs [(near_MOf h).le, MOf_le h]

/-- Proof of Proposition D.4 on the tree machine, with X = N (2D + 1)^(δ²) β; the input has at most β bits in the sense
of Definition C.2. Trusted form: `Part3.BitsAndSteps`. -/
theorem sizes (cs ca : ℕ) : ∃ᵈ (h : ℕ) (e : Expo (ℕ × ℕ)) (c : BinaryTree), ∀ (k δ : ℕ) (U : LatData (EN k) (Fin δ))
    (η : ℚ) (β : ℕ), ParOk (2 ^ k, δ, η) → bits (U, η) ≤ β →
      SizeBounds cs ca c U η (2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2) β h e := by
  have pos (x : Input) : 0 < bits (x.U, x.η) := two_pos.trans_le x.two_le_bits
  have large (x : Input) : 2 ^ Const.CM ≤ x.room :=
    (two_pow_le_DOf x.ok).trans ((DOf_le_pow x.ok).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  have power {n} (h : PBd (printedInputs Input.room) n) :
      ∃ᵈ (a : ℕ) (b : ℕ), ∀ x, n x ≤ x.room ^ a * bits (x.U, x.η) ^ b :=
    h.exists_pow_mul_pow (by simp [Const.values]) large pos
  have hF := sizes_bits cs ca
  obtain ⟨c, K, Z, hK, hZ, sim⟩ := hF.simZ
  obtain ⟨Q, hQ, asks⟩ := hF.asks
  obtain ⟨O, hO, out⟩ := hF.small
  obtain ⟨V, hV, notes⟩ := hF.records
  obtain ⟨B, hB, events⟩ := pbd_events un_degree un_rank poly_printed.fst poly_printed.snd Input.ok pbd_room
  obtain ⟨m, hm, answer_le⟩ := answers cs ca hQ
  obtain ⟨m', hm', bits_le⟩ := hQ.instance_bits
  obtain ⟨C, C', steps⟩ := power ((((hK.add ((PBd.const 16).mul hZ)).max hQ).add (.const 1)).mul
    ((PBd.const 1).add hB))
  obtain ⟨b, b', calls⟩ := power hQ
  obtain ⟨o, o', output⟩ := power hO
  obtain ⟨z, z', space⟩ := power (hK.max hZ)
  obtain ⟨p, p', printed⟩ := power hm'
  obtain ⟨h, h', held⟩ := power (hm.max hV)
  refine ⟨max h h', ⟨(C, C'), (b, b'), (o, o'), (z, z'), (p, p')⟩, c, fun k δ U η β ok hβ => ?_⟩
  let x : Input := ⟨k, δ, U, η, ok⟩
  have room : 0 < x.room := by positivity
  refine .mono (β := bits (U, η)) ?_ room ((pos x).trans_le hβ) hβ le_rfl le_rfl
  have product : x.room ^ h * bits (U, η) ^ h' ≤ (x.room * bits (U, η)) ^ max h h' := by
    rw [mul_pow x.room]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right room (le_max_left ..)) (Nat.pow_le_pow_right (pos x) (le_max_right ..))
  obtain ⟨answer, value⟩ := max_le_iff.1 ((held x).trans product)
  have hE := (wp_mono_laws (L := (gaussBits cs).add (.on (correct (RankTwo.a0 (2 ^ k)))))
    (L' := gaussTwo (RankTwo.a0 (2 ^ k))) (fun | .inl q => gaussBits_subset cs q | .inr _ => le_rfl) le_rfl
      le_rfl).trans (events x)
  have := @inj_two k
  refine ⟨⟨(sim x).mono (le_of_max_le_left (space x)) (le_of_max_le_right (space x)),
    fun v o => (notes x v o).trans value,
    fun a o => (out x a o).trans (output x),
    (asks x).mono fun q e => ⟨e.trans (calls x), fun a ha => (answer_le x q e a ha).trans answer⟩⟩,
    ((asks x).and (approx_asks U ok).of_top).mono ?_, ?_⟩
  · rintro _ ⟨e, fits⟩ I rfl
    obtain ⟨valid, one_le, dim⟩ := fits
    have e : leafCount I ≤ Q x := (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans e)
    exact ⟨valid, one_le, dim, e.trans (calls x), (bits_le x I e).trans (printed x)⟩
  · let 𝒪 := twoOracles (k := k) cs ca (RankTwo.a0 (2 ^ k))
    refine (Sim.solves (𝒪 := 𝒪) ((sim x).sim.mono (le_max_left _ (Q x)))
      ((approx_sure U ok).mono fun _ => And.left).of_top
      ((asks x).mono fun q e => (𝒪.price_le q).trans (le_max_of_le_right e)) hE).mono ?_
    exact_mod_cast steps x

end Statement

end QL.Approx
