/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.TransferSvp
public import QL.P03.Sivp.Haar
import QL.Quantum.Texts.Close.Bounds
import QL.Prob.Test.Solvers
import QL.P03.Quick
import QL.P02.Quick
import QL.Quantum.Built.Tables
import QL.Data.Sizes.Total
import QL.Num.Logs.Basic

/-! # Paper 3, Corollary 18.9; Proposition 16.1 and Corollary 18.9 for programs -/

public section

namespace QL.P03

open QL.Common Alg Real

/-- The constant `C` of Corollary 18.9, in the bound for `n`, the approximation factor and the number of calls. -/
@[expose] def cSivpSvp : ℕ := max (10 ^ 8) P02.Rand.nZero

/-- The numbers `n` and `γ` of Corollary 18.9. -/
abbrev SvpDom : Type := {i : UnaryNumber × ℚ // cSivpSvp ≤ i.1.n ∧ 1 ≤ i.2}

/-- The rank `n`. -/
abbrev SvpDom.n (i : SvpDom) : ℕ := i.1.1.n

/-- The approximation factor `γ`. -/
abbrev SvpDom.γ (i : SvpDom) : ℚ := i.1.2

variable {n : ℕ} {γ : ℚ} {Θ : RatMatrix n n}

/-- The parameters for Proposition 16.1: `j = 1`. -/
abbrev SvpDom.par (i : SvpDom) (d : ℕ) : SvpPar := (i.1.1, ⟨1⟩, i.γ, (i.n + bitSize i.γ) ^ d)

/-! ## The numbers -/

private theorem one_le_root (hn : 1 ≤ n) (hγ : 1 ≤ γ) : 1 ≤ √(n * γ : ℝ) :=
  one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (mod_cast hn) (mod_cast hγ))

theorem svpLevel_pos : 0 < svpLevel γ Θ := zpow_pos two_pos _

/-- `2^(-t) ∈ [1, 2] · √(n γ) / nd(X)` -/
theorem inv_svpLevel_mem (hn : 1 ≤ n) (hγ : 1 ≤ γ) : (1 / svpLevel γ Θ : ℝ) ∈
    Set.Icc (√(n * γ) / Euclid.normalizedDet (latticeOf Θ))
    (2 * (√(n * γ) / Euclid.normalizedDet (latticeOf Θ))) := by
  have pos : 0 < √(n * γ : ℝ) / Euclid.normalizedDet (latticeOf Θ) :=
    div_pos (one_pos.trans_le (one_le_root hn hγ)) (isLat_latP Θ).nd_pos
  have lower := Int.self_le_zpow_clog (b := 2) one_lt_two (√(n * γ : ℝ) / Euclid.normalizedDet (latticeOf Θ))
  have upper := Int.zpow_clog_lt_mul one_lt_two pos
  rw [svpLevel]
  push_cast at *
  rw [zpow_neg, one_div, inv_inv]
  exact ⟨lower, upper.le⟩

theorem svpFactor_mem (hn : 1 ≤ n) (hγ : 1 ≤ γ) :
    (svpFactor cSvp n γ : ℝ) ∈ Set.Icc (cSvp * √(n * γ)) (2 * (cSvp * √(n * γ))) := by
  have one_le : 1 ≤ √(n * γ : ℝ) := one_le_root hn hγ
  have ceil_lt : (⌈√(n * γ : ℝ)⌉₊ : ℝ) < √(n * γ) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  rw [svpFactor, cSvp]
  push_cast
  exact ⟨by linarith [Nat.le_ceil √(n * γ : ℝ)], by linarith⟩

theorem svpFactor_pos (hn : 1 ≤ n) (hγ : 1 ≤ γ) : (0 : ℚ) < svpFactor cSvp n γ :=
  Nat.cast_pos.2 (Nat.mul_pos (by decide) (Nat.ceil_pos.2 (one_pos.trans_le (one_le_root hn hγ))))

/-- The output solves `HSVP^±` within `C √(n γ)`. -/
theorem sol_withBit (hn : 1 ≤ n) (hγ : 1 ≤ γ) {b y} (h : (SvpTask (⟨n⟩, ⟨1⟩, γ, b)).IsSolution (Θ, svpLevel γ Θ) y) :
    (P02.HermiteSVPOrDual n (svpFactor cSvp n γ : ℚ)).IsSolution Θ (withBit y) := by
  have nd_pos : 0 < Euclid.normalizedDet (latticeOf Θ) := (isLat_latP Θ).nd_pos
  have level_pos : (0 : ℝ) < svpLevel γ Θ := Rat.cast_pos.2 svpLevel_pos
  obtain ⟨le_inv, inv_le⟩ := inv_svpLevel_mem (Θ := Θ) hn hγ
  have le_factor : cSvp * √(n * γ : ℝ) ≤ (svpFactor cSvp n γ : ℚ) :=
    (svpFactor_mem hn hγ).1.trans_eq (Rat.cast_natCast _).symm
  obtain v | y := y
  · obtain ⟨indep, short⟩ := h
    refine ⟨(short 0).1, indep.ne_zero 0, (short 0).2.trans ?_⟩
    calc (cSvp * n * γ * svpLevel γ Θ : ℝ) ≤ cSvp * √(n * γ) * Euclid.normalizedDet (latticeOf Θ) := by logs
      _ ≤ _ := by gcongr
  · obtain ⟨mem, ne, short⟩ := h
    refine ⟨mem, ne, short.trans ?_⟩
    calc (1 / svpLevel γ Θ : ℝ) ≤ 2 * √(n * γ) / Euclid.normalizedDet (latticeOf Θ) :=
      inv_le.trans_eq (mul_div_assoc ..).symm
      _ ≤ cSvp * √(n * γ) / Euclid.normalizedDet (latticeOf Θ) := by gcongr; norm_num [cSvp]
      _ ≤ _ := by gcongr

private theorem total_hsvp (hn : 1 ≤ n) (hγ : 1 ≤ γ) :
    (P02.HermiteSVPOrDual n (svpFactor cSvp n γ : ℚ)).Total := fun Θ hΘ => by
  have root_le : √(n : ℝ) ≤ svpFactor cSvp n γ :=
    calc √(n : ℝ) ≤ √(n * γ) := sqrt_le_sqrt (le_mul_of_one_le_right n.cast_nonneg (mod_cast hγ))
      _ ≤ cSvp * √(n * γ) := le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num [cSvp])
      _ ≤ _ := (svpFactor_mem hn hγ).1
  obtain ⟨v, sol⟩ := total_HSVP hn root_le Θ hΘ
  exact ⟨(v, false), sol⟩

private theorem cHaar_mul_le (hn : 1 ≤ n) (hγ : 1 ≤ γ) :
    cHaar * √n * ((svpFactor cSvp n γ : ℚ) : ℝ) ≤ cSivpSvp * n * √γ := by
  have constant : 2 * cHaar * cSvp ≤ cSivpSvp := le_max_of_le_left (by norm_num [cHaar, cSvp])
  grw [Rat.cast_natCast, (svpFactor_mem hn hγ).2, ← constant]
  logs [cHaar, cSvp]

theorem poly_svpLevel {Γ : Ctx} {n : Γ.ι → ℕ} {γ : Γ.ι → ℚ} {Θ : ∀ i, RatMatrix (n i) (n i)} (hn : PolyU Γ n)
    (hγ : Poly Γ γ) (hΘ : Poly Γ Θ) (h : ∀ i, HasIndependentColumns (Θ i)) : Poly Γ fun i => svpLevel (γ i) (Θ i) := by
  have hx : PolyRad Γ fun i => √(n i * γ i) / Euclid.normalizedDet (latticeOf (Θ i)) := by poly
  refine (Poly.const 2).rat_zpow (hx.clog (.const 2)).int_neg
    (((PBd.size hx.inv.natFloor).add ((PBd.size hx.natCeil).add (.const 1))).of_le fun i => ?_)
  generalize √(n i * γ i : ℝ) / Euclid.normalizedDet (latticeOf (Θ i)) = x
  have small : Nat.log 2 ⌊x⁻¹⌋₊ ≤ ⌊x⁻¹⌋₊.size := Nat.log_le_size ..
  have large : Nat.clog 2 ⌈x⌉₊ ≤ ⌈x⌉₊.size := Nat.clog_le_size ..
  unfold Int.clog
  split <;> omega

theorem poly_svpFactor {Γ : Ctx} {n : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (hn : PolyU Γ n) (hγ : Poly Γ γ) :
    Poly Γ fun i => svpFactor cSvp (n i) (γ i) :=
  (Poly.const cSvp).nat_mul ((PolyRad.natCast hn.toPoly).mul (.ratCast hγ)).sqrt.natCeil

namespace SvpDom

variable (i : SvpDom)

private theorem big : 10 ^ 8 ≤ i.n := (le_max_left ..).trans i.2.1

private theorem one_le : 1 ≤ i.n := le_trans (by norm_num) i.big

private theorem one_le_γ : 1 ≤ i.γ := i.2.2

private theorem haarOk {B : RatMatrix i.n i.n} (hB : HasIndependentColumns B) :
    HaarOk (svpFactor cSvp i.n i.γ) (1 / 2) B :=
  .of_half_le ((le_max_right ..).trans i.2.1) (svpFactor_pos i.one_le i.one_le_γ) (by norm_num) hB

private theorem leafCount_add_le : leafCount i + 2 ≤ (i.n + bitSize i.γ) ^ 2 := by
  have le : leafCount i + 2 ≤ 2 * (i.n + bitSize i.γ) := by
    have γ_le : leafCount i.γ ≤ bitSize i.γ := leafCount_le_length_bitsOf i.γ
    have big := i.big
    change (BinaryTree.ofUnary i.n).size + leafCount i.γ + 2 ≤ _
    rw [BinaryTree.size_ofUnary]
    omega
  exact le.trans ((Nat.mul_le_mul_right _ (by have := i.big; omega)).trans_eq (sq _).symm)

omit i in
/-- The instances have size polynomial in `n` and the size of `γ`, with the exponent `d`. -/
@[expose] def Sizes (d : ℕ) : Prop :=
  ∀ (i : SvpDom) (Θ : RatMatrix i.n i.n), HaarQuery Θ → bitSize (Θ, svpLevel i.γ Θ, i.γ) ≤ (i.n + bitSize i.γ) ^ d

omit i in
theorem exists_sizes : ∃ᵈ d : ℕ, Sizes d := by
  have hn : PolyU (.of SvpDom) n := Poly.self.val.fst
  have hγ : Poly (.of SvpDom) γ := Poly.self.val.snd
  have instance_size := Poly.un_bitSize (Γ := (Ctx.of SvpDom).ext _ fun i (Θ : RatMatrix i.n i.n) => HaarQuery Θ)
    (Poly.var.mk ((poly_svpLevel hn.weaken hγ.weaken .var fun p => And.left p.2.2).mk hγ.weaken))
  obtain ⟨K, hK, le⟩ := instance_size.bd.of_ext (.of_le ((hn.bd.add (.const 2)).pow 8) fun _ _ h => h.2)
  obtain ⟨d, hd⟩ := hK.exists_le
  refine ⟨2 * d, fun i Θ h => (le i Θ h).trans ((hd i).trans ?_)⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left i.leafCount_add_le _

private theorem inst {d Θ} (h : HasIndependentColumns Θ)
    (le : bitSize (Θ, svpLevel i.γ Θ, i.γ) ≤ (i.n + bitSize i.γ) ^ d) :
    (SvpTask (i.par d)).IsInstance (Θ, svpLevel i.γ Θ) :=
  ⟨le_trans (by norm_num) i.big, i.one_le_γ, h, svpLevel_pos, le_rfl, i.one_le, le⟩

end SvpDom

/-! ## Corollary 18.9 for boxes -/

/-- The algorithm for `HSVP^±` in the proof of Corollary 18.9. -/
private theorem does_hsvp [HMode] [Phase] [Among] {e d : ℕ} {T}
    (h : ToAlg (fun (w : Par SvpPar) β => Solver (SVP (w.1.1.n + 1) w.1.2.2.1) (w.1.2.2.2 ^ e) β)
      (fun i => (SvpTask i).IsInstance) (fun i => Wins (SvpTask i) fun _ => 1 / 2) (fun i => cSvp * i.2.1.n) T)
    (hd : SvpDom.Sizes d) {Γ : Ctx} {w : Γ.ι → Par SvpDom} {Θ : ∀ j, RatMatrix (w j).1.n (w j).1.n}
    (hw : Γ.Le (ParCtx SvpDom) w) (hΘ : Poly Γ Θ) (query : ∀ j, HaarQuery (Θ j)) :
    HDoes Γ (fun j => (w j).2.1.n) (fun j => (w j).2.2.n) (fun _ => 1) (fun _ => cSvp * 1)
      (fun j _ => hsvpBySolver (w j).1.γ (fun Θ x => T ((w j).1.par d) (Θ, x)) (Θ j))
      (fun j β μ => Solver (SVP ((w j).1.n + 1) (w j).1.γ) (((w j).1.n + bitSize (w j).1.γ) ^ (d * e)) β →
        1 / 2 ≤ (P02.HermiteSVPOrDual (w j).1.n (svpFactor cSvp (w j).1.n (w j).1.γ : ℚ)).wins (Θ j) μ) tolerance := by
  have hn : PolyU Γ fun j => (w j).1.n := hw.param.val.fst
  have hγ : Poly Γ fun j => (w j).1.γ := hw.param.val.snd
  have bound := (Poly.un_pow (hn.un_add (Poly.un_bitSize hγ)) d).toPoly
  have par : Poly Γ fun j => (w j).1.par d := hn.mk ((Poly.const _).mk (hγ.mk bound))
  have inst j := (w j).1.inst (query j).1 (hd _ _ (query j))
  refine .stored _ (poly_svpLevel hn hγ hΘ fun j => (query j).1) ?_
  have call :=
    h.does (Γ := Γ.ext _ fun j y => y = svpLevel (w j).1.γ (Θ j)) (w := fun p => ((w p.1).1.par d, (w p.1).2))
    (x := fun p => (Θ p.1, svpLevel (w p.1).1.γ (Θ p.1))) (hw.reparam par).ext
    (hΘ.weaken.mk (Poly.var.congr (·.2.2))) (inst ·.1)
  refine (call.step (f := fun _ o => o.map withBit) _ (by poly [withBit])).imp ?_ fun _ _ _ => trivial
  rintro ⟨j, _⟩ β _ ⟨ν, wins, rfl⟩ hβ
  refine (wins (by rwa [pow_mul] at hβ) (inst j)).trans ?_
  rw [Search.wins, Search.wins, PMF.pr_map]
  exact PMF.pr_mono _ fun o ⟨y, hy, sol⟩ =>
    ⟨_, Option.mem_map_of_mem _ hy, sol_withBit (w j).1.one_le (w j).1.one_le_γ sol⟩

/-- P03 Corollary 18.9, for boxes. -/
theorem toAlg_sivpSvp {e d : ℕ} (he : SvpSizes e) (hd : SvpDom.Sizes d) [HMode] [Phase] [Among] [P02.Turns]
    [P02.Turns.Built] :
    ToAlg (I := fun i : SvpDom => RatMatrix i.n i.n) (O := fun i _ => Family i.n)
      (fun w β => Solver (SVP (w.1.n + 1) w.1.γ) ((w.1.n + bitSize w.1.γ) ^ (d * e)) β) (fun _ => HasIndependentColumns)
      (fun i => Wins (SIVP i.n (cSivpSvp * i.n * √i.γ)) fun _ => 1 - 2⁻¹ ^ i.n) (fun i => cSivpSvp * i.n ^ 2)
      fun i => sivpBySolver i.γ (fun Θ T => Svp.printed i.γ T Θ 1) cSvp := by
  let Γ := RedCtx fun (i : SvpDom) (B : RatMatrix i.n i.n) => HasIndependentColumns B
  have hw : Γ.Le (ParCtx SvpDom) (·.1) := Ctx.Le.refl.ext
  have hn : PolyU Γ (·.1.1.n) := hw.param.val.fst
  have ok (z : Γ.ι) := z.1.1.haarOk z.2.2
  have queries (m : ℕ) : ⌊(cQuery * m ^ 2 / (1 / 2) : ℚ)⌋₊ ≤ 2000 * m ^ 2 :=
    Nat.floor_le_of_le (le_of_eq (by rw [cQuery]; push_cast; ring))
  refine .of_does (by poly) (.stored _ (poly_svpFactor hn hw.param.val.snd).rat_natCast ?_)
  let Δ := Γ.ext (fun _ => ℚ) fun z y => y = (svpFactor cSvp z.1.1.n z.1.1.γ : ℚ)
  have hsvp := does_hsvp (toAlg_fromSvp he) hd (Γ := Δ.ext (fun p => RatMatrix p.1.1.1.n p.1.1.1.n) fun _ => HaarQuery)
    (w := (·.1.1.1)) (Θ := (·.2.1)) hw.ext⁺ .var (·.2.2)
  have time := fast_haarText (Γ := Δ) hn.weaken (Poly.var.congr (·.2.2)) Poly.var.weaken _ fun p => ok p.1
  have count (p : Δ.ι) := total_eq_queryPrice.trans_le ((haarText_count
    (ans := askAns (haarBd (svpFactor cSvp p.1.1.1.n p.1.1.1.γ))) (ok p.1)).trans (Nat.cast_le.2 (queries _)))
  have run := HDoes.via (Γ := Δ) (a := (·.1.1.2.1.n)) (o := (·.1.1.2.2.n)) (c := fun _ => cSvp * 1)
    (Q := fun p _ => hsvpBySolver p.1.1.1.γ fun Θ T => Svp.printed p.1.1.1.γ T Θ 1)
    (L := fun ⟨⟨⟨i, _⟩, _⟩, _⟩ β Θ μ => Solver (SVP (i.n + 1) i.γ) ((i.n + bitSize i.γ) ^ (d * e)) β →
      HasIndependentColumns Θ → 1 / 2 ≤ (P02.HermiteSVPOrDual i.n (svpFactor cSvp i.n i.γ : ℚ)).wins Θ μ)
    (hsvp.imp fun _ _ _ wins hβ _ => wins hβ) time (fun p => haarText_asks (ok p.1)) count
  refine (run.imp ?_).calls fun _ => ?_
  · rintro ⟨⟨⟨i, _⟩, B, hB⟩, _⟩ β μ law hβ -
    obtain ⟨spare, solver⟩ := (total_hsvp i.one_le i.one_le_γ).exists_orc (p := 1 / 2)
    obtain ⟨𝒪, wins, law⟩ := law fun Θ _ => ⟨spare Θ, fun _ => solver Θ⟩
    have solves : RandomFunction.Solves 𝒪 (P02.HermiteSVPOrDual i.n (svpFactor cSvp i.n i.γ : ℚ)) (1 / 2) := (wins · hβ)
    have haar := haarText_prob_clip (i.haarOk hB) fun ν _ basis => (solves.le_success ν basis).trans_eq' (by norm_num)
    exact (law.le_pr_of_prob haar).trans ((sub_SIVP (cHaar_mul_le i.one_le i.one_le_γ)).wins_le hB μ)
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (le_max_of_le_left (by norm_num [cSvp]))

/-! ## Programs -/

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G]

private theorem size_pos {α : Type} [Enc α] {x : α} : 0 < bitSize x :=
  (enc x).size_pos.trans_le (leafCount_le_length_bitsOf x)

/-- «We regard the qubits of these output bits as the output register»: solutions have less than `C b³` bits. -/
theorem SolvesUpTo.cut [Gates.Kitted G] {V : QuantumCircuit G} {b C : ℕ} (h : SolvesUpTo V (SVP (n + 1) γ) b)
    (le : bitSize γ ≤ b) (hC : 512 ≤ C) : SolvesUpTo (V.resize b (C * b ^ 3)) (SVP (n + 1) γ) b := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  refine ⟨h.1.resize .., fun x hx hb => (h.2 x hx hb).trans (wins_mono fun y hy => le_orc_resize h.1 hb ?_)⟩
  calc bitSize y < 64 * (b + leafCount γ) ^ 3 := bitSize_lt_of_fits (Svp.fits γ) hx hb hy
    _ ≤ 64 * (b + b) ^ 3 := by gcongr; exact (leafCount_le_length_bitsOf γ).trans le
    _ = 512 * b ^ 3 := by ring
    _ ≤ C * b ^ 3 := by gcongr

section
variable [Gates.Turned G]

/-- From a reduction to programs, with registers whose lengths are computed from the input. -/
private theorem exists_upTo {ι : Type} [Enc ι] {I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)]
    [∀ i x, Enc (O i x)] [∀ i x, Enc.Injective (O i x)] {Hyp inst Goal c} {P : P02.Turns → _}
    (h : ∀ [HMode] [Phase] [Among] [τ : P02.Turns] [P02.Turns.Built], ToAlg (I := I) (O := O) Hyp inst Goal c (P τ))
    {κ : Type} {α : κ → Type} [∀ j, Enc (α j)] {g : ∀ j, α j} {V : κ → QuantumCircuit G} {b o : κ → ℕ} {i : κ → ι}
    {x : ∀ j, I (i j)} (wf : ∀ j, (V j).WellFormed) (hx : ∀ j, inst (i j) (x j)) (hb : PolyU (told 1 g) b)
    (ho : PolyU (told 1 g) o) (hi : Poly (told 1 g) fun j => (i j, x j)) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ), ∀ _ : Form,
    ∃ (τ : QuickTurns (Form.gates G)) (E : HEnv) (D : _), Attains Hyp Goal tolerance E D ∧ ∀ j,
      (∀ (Q : ℝ) Φ, c (i j) ≤ Q →
        (∀ μ, D (i j, ⟨b j⟩, ⟨o j⟩) (x j) (((V j).resize (b j) (o j)).box ((wf j).resize ..) (QuantumCircuit.blank _) E)
          μ → Φ μ) →
            Both.UsesUpTo (.made s s' e) (g j) (V j) (b j) (o j) Q Φ) ∧
        Both.FollowsUpTo (.made s s' e) (g j) (V j) (b j) (o j) (P τ (i j) (x j)) := by
  have given : Poly (told 1 fun j => (g j, V j)) fun j => (g j, V j) := poly_told.2
  have le : (told 1 fun j => (g j, V j)).Le (told 1 g) id :=
    have input := (Poly.const (UnaryNumber.mk 1)).mk given.fst
    input.le_given
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', e, forms⟩ := exists_forms words (V := fun j => (V j).resize (b j) (o j))
    (P := fun κ => P κ.turns) (@fun _ _ _ κ built _ _ => @h _ _ _ κ.turns built.turns)
    (fun j => (wf j).resize ..) hx hi hb ho (Poly.un_bitSize poly_told.2) le
    (given.snd.circuit_resize (hb.le le) (ho.le le)) (.const 1) (.const 1) fun _ => le_rfl
  refine ⟨s, s', e, fun φ => ?_⟩
  obtain ⟨E, D, red, runs⟩ := forms φ
  refine ⟨Form.quickTurns words, E, D, red, fun j => ?_⟩
  obtain ⟨μ, within, run⟩ := runs j
  cases φ
  · exact ⟨fun Q _ hQ hΦ => ⟨μ, hΦ μ within, run.1.1.calls_mono (Nat.le_floor hQ)⟩, run.2⟩
  · exact ⟨fun _ _ _ hΦ => ⟨μ, hΦ μ within, run.1⟩, run.2⟩
  · obtain ⟨⟨finds, ν, calls, near⟩, follows⟩ := run
    exact ⟨fun Q _ hQ hΦ => ⟨μ, hΦ μ within, finds, ν, calls.calls_mono (Nat.le_floor hQ), near⟩, follows⟩

private theorem size_le_triple {α β δ : Type} [Enc α] [Enc β] [Enc δ] {x : α} {y : β} {z : δ} :
    bitSize z ≤ bitSize (x, y, z) := by
  rw [bitSize_pair, bitSize_pair]
  omega

variable (G) in
/-- The situations of Proposition 16.1. -/
private structure TransferCase : Type where
  (n j : ℕ)
  (γ T : ℚ)
  B : RatMatrix n n
  V : QuantumCircuit G
  inst : (SvpTask (⟨n⟩, ⟨j⟩, γ, bitSize (B, T, γ))).IsInstance (B, T)
  le : j ≤ n
  wf : V.WellFormed

variable (G) in
/-- No assumption. P03 Proposition 16.1. The hypotheses can be satisfied: `exists_solvesUpTo_SVP`. -/
theorem exists_transferFromSVP (e : ℕ) (he : SvpSizes e) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), TransferFromSVP G (max cSvp e) (.made s s' d) := by
  have given : Poly (told 1 fun z : TransferCase G => (z.γ, z.B, z.T, z.j)) fun z => (z.γ, z.B, z.T, z.j) :=
    poly_told.2
  have hγ := given.fst
  have hB := given.snd.fst
  have hT := given.snd.snd.fst
  have hn := hB.enum_of_matrix.un
  have hj := PolyU.of_le given.snd.snd.snd hn TransferCase.le
  have hs := Poly.un_bitSize (hB.mk (hT.mk hγ))
  have hb := Poly.un_pow hs (max cSvp e)
  obtain ⟨s, s', d, forms⟩ := exists_upTo (toAlg_fromSvp he) (g := fun z : TransferCase G => (z.γ, z.B, z.T, z.j))
    (V := (·.V))
    (i := fun z => (⟨z.n⟩, ⟨z.j⟩, z.γ, bitSize (z.B, z.T, z.γ))) (x := fun z => (z.B, z.T)) (·.wf) (·.inst) hb
    (Poly.un_mul (.un_const (max cSvp e)) (Poly.un_pow hb 3))
    ((hn.mk (hj.mk (hγ.mk hs.toPoly))).mk (hB.mk hT))
  refine ⟨s, s', d, inferInstance, inferInstance, inferInstance, quickSvp, fun φ => ?_⟩
  obtain ⟨τ, E, _, h, uses⟩ := forms φ
  refine ⟨τ, fun n j γ T B V hn hγ hB hT hj hj' hV => ?_⟩
  have le : (cSvp : ℝ) ≤ (max cSvp e : ℕ) := Nat.cast_le.2 (le_max_left ..)
  have inst : (SvpTask (⟨n⟩, ⟨j⟩, γ, bitSize (B, T, γ))).IsInstance (B, T) := ⟨hn, hγ, hB, hT, hj, hj', le_rfl⟩
  refine ⟨(uses ⟨n, j, γ, T, B, V, inst, hj', hV.1⟩).2,
    (uses ⟨n, j, γ, T, B, V, inst, hj', hV.1⟩).1 _ _ (by push_cast at le ⊢; gcongr) fun μ hμ => ?_⟩
  have cut := hV.cut (C := max cSvp e) (size_le_triple.trans (Nat.le_self_pow (by simp [cSvp]) _))
    (le_max_of_le_left (by decide))
  refine (h.le_wins (w := ((⟨n⟩, ⟨j⟩, γ, bitSize (B, T, γ)), ⟨_⟩, ⟨_⟩))
    ((cut.mono (.refl _) (Nat.pow_le_pow_right size_pos (le_max_right ..))).solver E) hμ inst).trans
    (PMF.pr_mono _ ?_)
  rintro _ ⟨v | y, mem, sol⟩
  · exact ⟨_, mem, sol.1, fun k => ⟨(sol.2 k).1, (sol.2 k).2.trans (by gcongr)⟩⟩
  · exact ⟨_, mem, sol⟩

variable (G) in
/-- The situations of Corollary 18.9. -/
private structure SivpCase : Type where
  i : SvpDom
  B : RatMatrix i.n i.n
  V : QuantumCircuit G
  basis : HasIndependentColumns B
  wf : V.WellFormed

/-- With the registers of a solver cut to what is read, the algorithm of Corollary 18.9 succeeds. -/
private theorem wins_sivpSvp {e : ℕ} {E D} (h : Attains (I := fun i : SvpDom => RatMatrix i.n i.n)
      (O := fun i _ => Family i.n) (fun w β => Solver (SVP (w.1.n + 1) w.1.γ) ((w.1.n + bitSize w.1.γ) ^ e) β)
      (fun i => Wins (SIVP i.n (cSivpSvp * i.n * √i.γ)) fun _ => 1 - 2⁻¹ ^ i.n) tolerance E D)
    {i : SvpDom} {V : QuantumCircuit G} {B μ}
    (hV : SolvesUpTo V (SVP (i.n + 1) i.γ) ((i.n + bitSize i.γ) ^ max cSivpSvp e))
    (hμ : D (i, ⟨_⟩, ⟨_⟩) B ((V.resize ((i.n + bitSize i.γ) ^ max cSivpSvp e)
      (max cSivpSvp e * ((i.n + bitSize i.γ) ^ max cSivpSvp e) ^ 3)).box (hV.1.resize ..) (QuantumCircuit.blank _) E) μ)
    (hB : HasIndependentColumns B) : 1 - 2⁻¹ ^ i.n ≤ (SIVP i.n ((max cSivpSvp e : ℕ) * i.n * √i.γ)).wins B μ := by
  have le : (cSivpSvp : ℝ) ≤ (max cSivpSvp e : ℕ) := Nat.cast_le.2 (le_max_left ..)
  have big : 512 ≤ max cSivpSvp e := le_max_of_le_left (le_max_of_le_left (by norm_num))
  have cut := hV.cut ((Nat.le_add_left ..).trans (Nat.le_self_pow (by omega) _)) big
  have solver := (cut.mono (.refl _) (Nat.pow_le_pow_right (Nat.add_pos_right _ size_pos) (le_max_right ..))).solver E
  exact (h.le_wins (w := (i, ⟨_⟩, ⟨_⟩)) solver hμ hB).trans ((sub_SIVP (by gcongr)).wins_le hB _)

variable (G) in
/-- No assumption. Corollary 18.9.
The hypotheses can be satisfied: `exists_solvesUpTo_SVP`. -/
theorem exists_sivpFromSVP (e₁ e₂ : ℕ) (h₁ : SvpSizes e₁) (h₂ : SvpDom.Sizes e₂) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), SIVPFromSVP G (max cSivpSvp (e₂ * e₁)) (.made s s' d) := by
  set e := e₂ * e₁
  have given : Poly (told 1 fun z : SivpCase G => (z.i.γ, z.B)) fun z => (z.i.γ, z.B) := poly_told.2
  have hn := given.snd.enum_of_matrix.un
  have hb := Poly.un_pow (hn.un_add (Poly.un_bitSize given.fst)) (max cSivpSvp e)
  obtain ⟨s, s', d, forms⟩ := exists_upTo (toAlg_sivpSvp h₁ h₂) (g := fun z : SivpCase G => (z.i.γ, z.B)) (V := (·.V))
    (i := (·.i))
    (x := (·.B)) (·.wf) (·.basis) hb (Poly.un_mul (.un_const (max cSivpSvp e)) (Poly.un_pow hb 3))
    (((hn.mk given.fst).mk given.snd).of_enc fun _ => rfl)
  refine ⟨s, s', d, cSvp, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨quickSvp, P02.Rand.Logs.quick⟩, ⟨by decide, le_max_of_le_left (le_max_of_le_left (by norm_num [cSvp]))⟩,
    fun φ => ?_⟩
  obtain ⟨τ, E, _, h, uses⟩ := forms φ
  refine ⟨τ, fun n γ V hn hγ hV B hB => ?_⟩
  have le : (cSivpSvp : ℝ) ≤ (max cSivpSvp e : ℕ) := Nat.cast_le.2 (le_max_left ..)
  let i : SvpDom := ⟨(⟨n⟩, γ), (le_max_left ..).trans hn, hγ⟩
  exact ⟨(uses ⟨i, B, V, hB, hV.1⟩).1 _ _ (by push_cast at le ⊢; gcongr) fun μ hμ => wins_sivpSvp h hV hμ hB,
    (uses ⟨i, B, V, hB, hV.1⟩).2⟩

variable (G) in
/-- Corollary 18.9 with the steps counted as in Fact 2.2: the templates are plain. -/
theorem exists_sivpFromSVP_plain (e₁ e₂ : ℕ) (h₁ : SvpSizes e₁) (h₂ : SvpDom.Sizes e₂) :
    let C := max cSivpSvp (e₂ * e₁)
    ∃ (R : PolyOracleProgram) (d : ℕ), ∀ (n : ℕ) (γ : ℚ) (V : QuantumCircuit G),
      let b := (n + bitSize γ) ^ C; let V' := V.resize b (C * b ^ 3)
      C ≤ n → 1 ≤ γ → SolvesUpTo V (SVP (n + 1) γ) b → ∀ B, HasIndependentColumns B →
        R.RunsTemplates 0 (γ, B) (V'.spec G) (fun T => T.WellFormed b (C * b ^ 3) ∧ T.Plain) (C * n ^ 2)
          ((bitSize (γ, B) + 2) ^ d) (1 - 2⁻¹ ^ n ≤ (SIVP n (C * n * √γ)).wins B ·) := by
  intro C
  have given : Poly (told 0 fun z : SivpCase G => (z.i.γ, z.B)) fun z => (z.i.γ, z.B) := poly_told.2
  have hn := given.snd.enum_of_matrix.un
  have hb := Poly.un_pow (hn.un_add (Poly.un_bitSize given.fst)) C
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨R, d, E, _, h, runs⟩ := exists_plain words ⟨_, toAlg_sivpSvp h₁ h₂⟩
    (V := fun z : SivpCase G => z.V.resize _ _) (i := (·.i)) (x := (·.B)) (fun z => z.wf.resize ..) (·.basis)
    (((hn.mk given.fst).mk given.snd).of_enc fun _ => rfl) hb (Poly.un_mul (.un_const C) (Poly.un_pow hb 3))
  refine ⟨R, d, fun n γ V hn hγ hV B hB => ?_⟩
  let i : SvpDom := ⟨(⟨n⟩, γ), (le_max_left ..).trans hn, hγ⟩
  obtain ⟨μ, hμ, run⟩ := runs ⟨i, B, V, hB, hV.1⟩
  exact ⟨run.runs.imp fun _ same => same ▸ wins_sivpSvp h hV hμ hB,
    run.calls.mono (Nat.mul_le_mul_right _ (le_max_left ..)), run.size⟩

end

/-! ## The hypotheses can be satisfied -/

variable (G) [Gates.Kitted G]

/-- The hypothesis on the circuit can be satisfied: a table of solutions. -/
theorem exists_solvesUpTo {I Y : Type} [Enc I] [Enc.Injective I] [Enc Y] [Enc.Injective Y]
    {A : Search I fun _ => Y} (h : A.Total) (b : ℕ) :
    ∃ V : QuantumCircuit G, V.Unitary ∧ SolvesUpTo V A b :=
  have ⟨V, wf, unitary, wins⟩ := QuantumCircuit.exists_wins_upTo G h b
  ⟨V, unitary, wf, fun x hx le => le_of_le_of_eq (by norm_num) (wins x hx le).symm⟩

/-- Witness: the hypotheses of Proposition 16.1 and Corollary 18.9 can be met. -/
theorem exists_solvesUpTo_SVP (n b : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) : ∃ V : QuantumCircuit G, SolvesUpTo V (SVP (n + 1) γ) b :=
  (exists_solvesUpTo G (total_SVP n.succ_pos hγ) b).imp fun _ h => h.2

end QL.P03
