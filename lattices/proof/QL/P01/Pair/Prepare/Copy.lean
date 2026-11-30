/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Prepare.State
public import QL.P01.Pair.Prepare.Poly
import QL.Algo.Lattice.Rat.Sizes
import QL.LinAlg.Det.Entries
import QL.P01.Pair.Prepare.Deviation
import QL.Quantum.Built.Prepare.FineOp
import QL.P01.Pair.Poly
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic
import QL.Quantum.Stages.Rules.Forms

/-! # Preparation of class states: the circuit of Theorem 34.3 (Section 34.4) -/

public section

namespace QL.Pair

open Crypto Crypto.Quantum Matrix QL.Ket Real
open Sieve (permRep)

variable {Q : QCtx} (hQ : Q.Ok) {r β d ν : Q.par.ι → ℕ} {aSq R₁Sq ε : Q.par.ι → ℚ} (hr : PolyU Q.par r)
  (hβ : PolyU Q.par β) (hd : Poly Q.par d) (hν : PolyU Q.par ν) (ha : Poly Q.par aSq) (hR : Poly Q.par R₁Sq)
  (hε : Poly Q.par ε) {RM : Q.all.ι → ℝ}
include hQ hd hν ha hR

variable [Extra]
  {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)] [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)]
  [∀ j, Enc.Injective (ι j)] {D : ∀ j, Input (ι j) (r (Q.π j))} (hD : Poly Q.all D)
include hD

omit [Extra] in
private theorem fast_inputs
    (h : ∀ j, CopyInput (D j) (RM j) (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j)) (R₁Sq (Q.π j)) (ε (Q.π j)))
    (hb : Poly Q.all fun j => (D j).held) :
    Scheme.Fast Q.all fun j => (D j).scheme (ν (Q.π j)) (d (Q.π j)) (aSq (Q.π j) * R₁Sq (Q.π j)) :=
  fast_scheme hD (fun j => (h j).toData) hb (hQ.poly hν) (hQ.poly ha) (hQ.poly hR) (hQ.poly hd)

/-- `F(Y)` is written beside the registers of `Y`. -/
private theorem stg_forward
    (h : ∀ j, CopyInput (D j) (RM j) (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j)) (R₁Sq (Q.π j)) (ε (Q.π j)))
    (hb : Poly Q.all fun j => (D j).held) {w : Q.all.ι → ℕ} {A : Q.all.ι → Type} [∀ j, Enc (A j)]
    [∀ j, Enc.Injective (A j)] (samples : Q.Reg fun j => Samples (ν (Q.π j)) (r (Q.π j)) (w j) (A j)) :
    let rounds j (s : Samples _ _ (w j) (A j)) := forwardRounds (D j).S (D j).held
      (aSq (Q.π j) * R₁Sq (Q.π j) * (r (Q.π j) + 2 * d (Q.π j)) / 3) s.coords
    QStg Q False ⊤ (fun j x => x.1 ∈ Set.range (Scheme.Ok.toStr (h := (h j).good.toOk))) fun j =>
      .computing (rounds j) (fun x => rounds j x.2) fun R =>
        .writes (fun s => (forwardFrom (D j).S (D j).Ω (D j).held R, s)) (·.1) := by
  intro rounds
  have strings := (fast_inputs hQ hd hν ha hR hD h hb).small_strings (h := fun j => (h j).good.toOk)
  have before := QCtx.Occ.of_small samples
  have after := (QCtx.Occ.of_small (strings.prod samples)).mono
    (P₁ := fun j x => x.1 ∈ Set.range (Scheme.Ok.toStr (h := (h j).good.toOk))) fun _ _ o => ⟨o, trivial⟩
  have computed {Γ : Ctx} {φ} (le : Γ.Le Q.all φ) {s : ∀ p, Samples _ _ (w (φ p)) (A (φ p))} (hs : Poly Γ s) :
      Poly Γ fun p => rounds (φ p) (s p) :=
    have rank := (Input.poly_v (hD.le le)).enum_of_fun.un
    poly_forwardRounds (hD.le le) (fun _ => (h _).toData) (hb.le le) ((hQ.poly hν).le le) ((hQ.poly ha).le le)
      ((hQ.poly hR).le le) ((hQ.poly hd).le le) (by poly [Samples.coords])
  have small := samples.image (f := rounds) (computed Ctx.Le.refl.ext .var)
  refine .computing hQ before after (.of_small small) (computed Ctx.Le.refl.ext .var)
    (computed Ctx.Le.refl.ext Poly.var.snd) (fun _ s _ => ⟨s, trivial, rfl⟩) (fun _ x _ => ⟨x.2, trivial, rfl⟩) ?_
  have value := poly_forwardFrom (Γ := Q.all.ext _ fun j R => ∃ s, True ∧ R = rounds j s) hD.weaken
    (fun _ => (h _).toData) hb.weaken (hQ.poly hν).weaken (hQ.poly ha).weaken (hQ.poly hR).weaken (hQ.poly hd).weaken
    .var fun p => p.2.2.elim fun _ e => ⟨_, e.2.symm⟩
  refine .writes (.map (hQ.ext small) (before.weaken.mono fun _ _ => And.left) (after.weaken.mono fun _ _ => And.left)
    (fun _ => Prod.snd) (value.weaken.mk .var) Poly.var.snd (fun _ _ _ => rfl) (fun p s o => ⟨?_, o.2⟩) nofun) [false]
    fun _ _ _ => rfl
  exact ⟨_, ((h p.1).toData.forward_eq _).symm.trans (congrArg (forwardFrom _ _ _) o.2)⟩

include hr hβ hε

/-- Theorem 34.3 for a parameter `a²` that is polynomially bounded and equals the number `a j` of the input `j`. -/
private theorem copy_of_bd [Extra.Had] (hb : Poly Q.all fun j => (D j).held) (bounded : PBd Q.par fun i => ⌈aSq i⌉₊)
    {a : Q.all.ι → ℚ} (same : (fun j => aSq (Q.π j)) = a)
    (h : ∀ j, CopyInput (D j) (RM j) (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (a j) (R₁Sq (Q.π j)) (ε (Q.π j))) :
    (QStg Q False ⊤ (fun j x => x ∈ Set.range (h j).toReg) fun j =>
      (D j).afterBases (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (a j) (R₁Sq (Q.π j)) (ε (Q.π j)) (D j).held) ∧
    ∀ j, ∃ c : ℂ, ‖c‖ = 1 ∧
      knorm ((h j).state - c • (h j).ideal) ≤ √(8 * r (Q.π j) * ν (Q.π j) * exp (-d (Q.π j))) + ε (Q.π j) := by
  subst same
  have error : Poly Q.par fun i => ε i / ν i := by poly
  have bits : PolyU Q.par fun i => copyBits (β i) := by poly [copyBits]
  have exponents : PolyU Q.par fun i => kleinBits (copyBits (β i)) := by poly [kleinBits]
  have width : PolyU Q.par fun i => copyWidth (r i) (β i) (ν i) (aSq i) (ε i) := by
    poly [copyWidth, PolyU.fineReg hr ha bounded error exponents]
  obtain ⟨staged, gaussian⟩ := superposition_fine (rev := False) hQ hr ha bounded error (Bases.poly_forms hb).fst
    (hQ.poly (ha.rat_mul hR)) (fun j => (h j).kleinData) bits width (fun j => (h j).bits_data) fun _ => le_max_left ..
  have coords : Poly Q.par fun i => (0 : Fin (r i) → ZMod (2 ^ copyWidth (r i) (β i) (ν i) (aSq i) (ε i))) := by poly
  have qubits : Poly Q.par fun i => (0 : CopyAnc (r i) (β i) (ν i) (aSq i) (ε i)) :=
    .fineAnc_zero hr ha bounded error exponents
  have stages := (fast_inputs hQ hd hν ha hR hD h hb).stg_classStagesBy
    (F' := fun j => backward (D j).S (D j).held (aSq (Q.π j) * R₁Sq (Q.π j))) hν width
    (staged.onZero (hQ.poly (coords.mk qubits))) (stg_forward hQ hd hν ha hR hD h hb)
    (fun j => (h j).toData.backward_toStr) (poly_backward hD.weaken (fun _ => (h _).toData) hb.weaken
      (hQ.poly hν).weaken (hQ.poly ha).weaken (hQ.poly hR).weaken .var)
  refine ⟨stages.iff (fun _ _ => .rfl) (by simp [CopyInput.toReg]), fun j => ?_⟩
  obtain ⟨-, c, hc, near⟩ := gaussian j
  rw [mat_fineSuperposition] at near
  exact (h j).exists_knorm_sub_le_of_gap hc near

variable
  (h : ∀ j, CopyInput (D j) (RM j) (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j)) (R₁Sq (Q.π j)) (ε (Q.π j)))

/-- The bound for `a²` in Lemma 34.2 is that of Step 3, `a² ≤ ν`: on every input `a² = min (a², ν)`. -/
private theorem copy_finite [Extra.Had] (hb : Poly Q.all fun j => (D j).held) :
    (QStg Q False ⊤ (fun j x => x ∈ Set.range (h j).toReg) fun j =>
      (D j).afterBases (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j)) (R₁Sq (Q.π j)) (ε (Q.π j)) (D j).held) ∧
    ∀ j, ∃ c : ℂ, ‖c‖ = 1 ∧
      knorm ((h j).state - c • (h j).ideal) ≤ √(8 * r (Q.π j) * ν (Q.π j) * exp (-d (Q.π j))) + ε (Q.π j) := by
  refine copy_of_bd hQ hr hβ hd hν (ha.rat_min hν.toPoly.rat_natCast) hR hε hD hb
    (hν.bd.of_le fun _ => Nat.ceil_le.2 (min_le_right ..)) (funext fun j => ?_) h
  obtain ⟨-, -, a_le⟩ := (h j).toData.le_number
  exact min_eq_left a_le

/-- The stages that follow the computation of the bases. -/
private theorem copy_afterBases [Extra.Had] (hb : Poly Q.all fun j => ((D j).e, (D j).e')) :
    QStg Q False ⊤ (fun j x => x ∈ Set.range (h j).toReg) fun j => .given (planes (D j).S (D j).e') fun p =>
      .given (forms (D j).S (D j).e) fun G => (D j).afterBases (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j))
        (R₁Sq (Q.π j)) (ε (Q.π j)) ⟨(D j).e, p, G⟩ := by
  have planes := poly_planes_e' hD (fun j => (h j).toOk) hb.snd
  refine .given_share hQ planes fun first => ?_
  replace hQ := hQ.ext planes.small
  have matrices :=
    (poly_forms_e hD (fun j => (h j).toOk) hb.fst).weaken (P := fun j p => p = Pair.planes (D j).S (D j).e')
  exact .given_share hQ matrices fun second => (copy_finite (hQ.ext matrices.small) hr hβ hd hν ha hR hε hD.weaken⁺
    (h ·.1.1) (Bases.poly_of hb.fst.weaken⁺ first.weaken second)).1

/-- The stages that follow the computation of the dual of the given basis of `M`. -/
private theorem copy_afterDual [Extra.Had] (dual : Poly Q.all fun j => (D j).dual) :
    QStg Q False ⊤ (fun j x => x ∈ Set.range (h j).toReg) fun j => .given ((D j).flags (D j).dual) fun F =>
      .given ((D j).coefficients (D j).dual F) fun μ => .given (μ.map reducingRows reducingRows) fun N =>
        .given ((D j).bases (D j).dual F N) fun b => .given (planes (D j).S b.2) fun p =>
          .given (forms (D j).S b.1) fun G => (D j).afterBases (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j))
            (R₁Sq (Q.π j)) (ε (Q.π j)) ⟨b.1, p, G⟩ := by
  have ok j := (h j).toOk
  have flags := poly_flags hD ok dual
  refine .given_share hQ flags fun first => ?_
  have hQ := hQ.ext flags.small
  have coefficients := poly_coefficients hD.weaken (fun _ => ok _) dual.weaken first
  refine .given_share hQ coefficients fun second => ?_
  replace hQ := hQ.ext coefficients.small
  have reductions := poly_reductions hD.weaken⁺ (fun _ => ok _) dual.weaken⁺ first.weaken second
  refine .given_share hQ reductions fun third => ?_
  replace hQ := hQ.ext reductions.small
  have bases := poly_reduced hD.weaken⁺ (fun _ => ok _) dual.weaken⁺ first.weaken⁺ third
  simp only [Input.bases_reductions]
  refine .given_share hQ bases fun fourth => ?_
  exact copy_afterBases (hQ.ext bases.small) hr hβ hd hν ha hR hε hD.weaken⁺ (h ·.1.1.1.1) fourth

/-- Theorem 34.3 as Section 36 uses it; `Iso.CopyCircuit` is read off it.
The circuit is constructed from `r`, `β`, `ν`, `d`, `ε`, `a²`, `R₁²` and takes the
form, the given bases, `Ω`, `(v_i)` and `(v'_i)` as input. It prepares `state`, written in strings; states are compared
up to a global phase (Convention A.9). -/
theorem copy_staged [Extra.Had] :
    (QStg Q False ⊤ (fun j x => x ∈ Set.range (h j).toReg) fun j =>
      (D j).prep (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j)) (R₁Sq (Q.π j)) (ε (Q.π j))) ∧
    ∀ j, Restricts id (h j).toReg (replicateCol Unit (h j).state)
        ((D j).prep (β (Q.π j)) (d (Q.π j)) (ν (Q.π j)) (aSq (Q.π j)) (R₁Sq (Q.π j)) (ε (Q.π j))).mat ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧
        knorm ((h j).state - c • (h j).ideal) ≤ √(8 * r (Q.π j) * ν (Q.π j) * exp (-d (Q.π j))) + ε (Q.π j) := by
  have computed := poly_bases hD fun j => (h j).toOk
  exact ⟨.given_share hQ (poly_dual hD) fun dual =>
      copy_afterDual (hQ.ext (poly_dual hD).small) hr hβ hd hν ha hR hε hD.weaken (h ·.1) dual,
    fun j => ⟨(h j).restricts_prep, (copy_finite hQ hr hβ hd hν ha hR hε hD h computed).2 j⟩⟩

omit hr hβ hε in
/-- `U_γ` on the strings that occur, for automorphisms `γ` and `γ⁻¹` that are induced by `X` and `X'`. -/
private theorem stg_strings (hb : Poly Q.all fun j => (D j).held) {γ : ∀ j, (D j).V ≃ₗ[ℤ] (D j).V}
    {X X' : ∀ j, Matrix (ι j) (ι j) ℚ} (hX : Poly Q.all X) (hX' : Poly Q.all X')
    (mem : ∀ j, X j ∈ nn (D j).L (D j).L ∧ X' j ∈ nn (D j).L (D j).L)
    (ind : ∀ j, Induces (quot (D j).L (D j).M) (X j) (γ j) ∧ Induces (quot (D j).L (D j).M) (X' j) (γ j)⁻¹) :
    let occurs j s := s ∈ Set.range (Scheme.Ok.toStr (h := (h j).good.toOk))
    QStg Q False occurs occurs fun j => .seq
      (.computing (imagesUnder (D j).S (D j).held (X j)) (fun x => imagesUnder (D j).S (D j).held (X j) x.2)
        fun R => .writes (fun s => (moveFrom (D j).S (D j).held R s, s)) (·.1))
      (Staged.map fun s => (s, (Pair.move (D j).S (D j).held (X j)).invFun s)).adj := by
  intro occurs
  have forth j := (h j).toData.move_toStr (mem j).1 (ind j).1
  have back j := (h j).toData.invFun_move_toStr (mem j).1 (ind j).1
  let both j (x : _ × _) := x.1 = Pair.move (D j).S (D j).held (X j) x.2 ∧ occurs j x.2
  have strings := (fast_inputs hQ hd hν ha hR hD h hb).small_strings (h := fun j => (h j).good.toOk)
  have one : Q.Occ _ occurs := .of_small strings
  have two : Q.Occ _ both := (one.prod one).mono fun j x ⟨e, l, e'⟩ => ⟨⟨_, by rw [e, ← e', forth]⟩, l, e'⟩
  have images {Γ : Ctx} {φ} (le : Γ.Le Q.all φ) {Y : ∀ j, Matrix (ι j) (ι j) ℚ} (hY : Poly Q.all Y) {s} (hs : Poly Γ s)
      (o : ∀ p, occurs (φ p) (s p)) : Poly Γ fun p => imagesUnder (D (φ p)).S (D (φ p)).held (Y (φ p)) (s p) :=
    poly_imagesUnder (hD.le le) (fun _ => (h _).toData) (hb.le le) hs o (hY.le le)
  have small := strings.image (f := fun j => imagesUnder (D j).S (D j).held (X j))
    (images Ctx.Le.refl.ext hX .var (·.2.2))
  have old : Poly (Q.all.ext _ occurs) fun p => (Pair.move (D p.1).S (D p.1).held (X p.1)).invFun p.2.1 :=
    (poly_moveFrom hD.weaken (fun _ => (h _).toData) hb.weaken .var (fun _ => (mem _).2)
      (images Ctx.Le.refl.ext hX' .var (·.2.2))).congr fun p => p.2.2.elim fun l e => by
        rw [← e, back, (h _).toData.move_toStr (mem _).2 (ind _).2]
  have erase : QStg Q True occurs both fun j => .map fun s => (s, (Pair.move (D j).S (D j).held (X j)).invFun s) := by
    refine .map hQ one two (fun _ => Prod.fst) (Poly.var.mk old) Poly.var.fst (fun _ _ _ => rfl) ?_ ?_
    · rintro j _ ⟨l, rfl⟩
      exact ⟨by rw [back, forth, smul_inv_smul], _, (back j l).symm⟩
    · rintro - j ⟨_, _⟩ ⟨e, l, rfl⟩
      obtain rfl : _ = Pair.move (D j).S (D j).held (X j) (Scheme.Ok.toStr l) := e
      refine ⟨_, ⟨_, (forth j l).symm⟩, fun s => ⟨congrArg Prod.fst, ?_⟩⟩
      rintro rfl
      rw [forth, back, inv_smul_smul]
  refine .seq (.computing hQ one two (.of_small small) (images Ctx.Le.refl.ext hX .var (·.2.2))
    (images Ctx.Le.refl.ext hX Poly.var.snd (·.2.2.2)) (fun _ s o => ⟨s, o, rfl⟩) (fun _ x o => ⟨x.2, o.2, rfl⟩) ?_)
    erase.adj
  refine .writes (.map (hQ.ext small) (one.weaken.mono fun _ _ => And.left) (two.weaken.mono fun _ _ => And.left)
    (fun _ => Prod.snd) (.mk ?_ .var) Poly.var.snd (fun _ _ _ => rfl) (fun p s o => ⟨⟨o.2 ▸ rfl, o.1⟩, o.2⟩) nofun)
    [false] fun _ _ _ => rfl
  refine (poly_moveFrom hD.weaken⁺ (fun _ => (h _).toData) hb.weaken⁺ .var (fun _ => (mem _).1)
    (Poly.var.weaken.congr ?_)).congr fun p => congrArg (moveFrom _ _ · _) p.2.2.2
  exact fun p => p.2.2.2.symm

/-- The action on the register of Theorem 34.3, for automorphisms `γ(a)` that are induced by matrices `X(a)`, with
inverses induced by `X'(a)`; the bases are part of the input. -/
theorem acting_move [Extra.Had] (bases : Poly Q.all fun j => (D j).held)
    {C : Q.all.ι → Type} [∀ j, Enc (C j)] (hC : Q.Reg C)
    {γ : ∀ j, C j → (D j).V ≃ₗ[ℤ] (D j).V} {X X' : ∀ j, C j → Matrix (ι j) (ι j) ℚ}
    (hX : Poly (Q.on C) fun p => X p.1 p.2.1) (hX' : Poly (Q.on C) fun p => X' p.1 p.2.1)
    (mem : ∀ j a, X j a ∈ nn (D j).L (D j).L ∧ X' j a ∈ nn (D j).L (D j).L)
    (ind : ∀ j a, Induces (quot (D j).L (D j).M) (X j a) (γ j a) ∧
      Induces (quot (D j).L (D j).M) (X' j a) (γ j a)⁻¹) :
    Stab.Acting Q False (fun j x => x ∈ Set.range (h j).toReg) fun j a => (D j).move (D j).held (X j a) := by
  have occ := (copy_staged hQ hr hβ hd hν ha hR hε hD h).1.tgt
  have samples := (QCtx.Occ.of_small (occ.small.of_leafCount_le (P := ⊤) fun _ s _ =>
    ⟨(none, s), ⟨(none, s), rfl⟩, Nat.le_add_left ..⟩)).weaken (P' := fun _ _ => True) (B := C)
  let occurs (p : (Q.on C).ι) s := s ∈ Set.range (Scheme.Ok.toStr (h := (h p.1).good.toOk))
  refine ⟨hQ, hC, occ, ((QStg.cleaned (P := occurs) (P' := occurs) (.given_share (hQ.ext hC) hX fun held => ?_)).first
    samples).iff (by simp [occurs, CopyInput.toReg]) (by simp [occurs, CopyInput.toReg])⟩
  exact stg_strings ((hQ.ext hC).ext hX.small) hd hν ha hR hD.weaken⁺ (h ·.1.1) bases.weaken⁺ held hX'.weaken
    (fun p => mem p.1.1 _) fun p => ind p.1.1 _

end QL.Pair
