/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Eff.Basic
public import QL.Quantum.Built.Prepare.Regev.Erasing
import QL.Quantum.Listing.Trusted.Block
import QL.Lattice.Smoothing.Smooth
public import QL.LinAlg.Matrix.Inverse
import QL.Quantum.Stages.Rules.Forms

/-! # Reg09, Lemmas 3.12 and 3.14: the circuits, their matrices and their compilation; Theorem 3.1 with its quantum
steps -/

public section

namespace QL.Reg09

open Common Cryptography Process Matrix Real Crypto Crypto.Quantum Ket Regev Staged
open scoped Kronecker

section
variable {n : ℕ} {Ξ : Type} {x : Query n Ξ}

/-! ## What the paper leaves open -/

/-- The sums are values of the normal distribution function; rotations by the library's words. -/
@[expose, reducible] noncomputable def Query.Valid.tools (h : x.Valid) : x.Tools where
  sums := lineSum n x.bits (x.fineBasis.den ^ 2 * (1 / (4 * x.w)))
  sums_spec := (wide_scaled h.pos h.isBasis_fine h.wide).isSums Query.fits (by omega)

noncomputable instance : StepMeans := ⟨inferInstance, lineSum, fun _ _ _ => isSums_lineSum⟩

/-- What the text of Lemma 3.14 hands to the circuit. -/
noncomputable abbrev Query.handed (x : Query n Ξ) : Handed n :=
  ((x.modulus, dualB x.B, x.fineBasis), x.fineBasis.den, (x.fineBasis.den : ℚ) • x.fineBasis, x.reduced)

/-- What the writer computes first: both inverses for Lemma 3.12, the width, the bits. -/
noncomputable abbrev Query.prepared (x : Query n Ξ) : (RatMatrix n n × RatMatrix n n) × ℚ × UnaryNumber :=
  ((x.handed.scaled⁻¹, x.reduced⁻¹), x.fineBasis.den ^ 2 * (1 / (4 * x.w)), ⟨x.bits⟩)

theorem Query.Valid.chosen (h : x.Valid) : h.tools.Chosen := ⟨rfl, rfl⟩

/-! ## Matrices -/

section
variable {l w : ℕ} {J N : Type} [Fintype J] [Fintype N] [DecidableEq J] [DecidableEq N] [Enc J] [Enc N]

omit [Fintype N] in
theorem mat_attached [Zero N] (start : Staged Unit (Words n w × J)) :
    (attached (N := N) l start).mat = funMatrix (attach l) * start.mat := by
  simp only [attached, ↓mat_seq_clean, mat_seq, mat_writes]

omit [Fintype J] [Fintype N] [DecidableEq N] [Enc J] [Enc N] in
theorem mat_transform_of {F : Staged (Words n l × N) (Words n l × N)} {A : Apx _ _ N} (e : F.mat = A.op) :
    (transform (w := w) (J := J) F).mat = (onSecond _ _ A).op := by
  ext
  simp [transform, e, onSecond, Apx.ctl, Ket.ctl]

end

theorem mat_before (h : x.Valid) : (h.tools.before x.handed).mat = replicateCol Unit x.before := by
  simp only [Query.Tools.before, mat_attached, Query.before, replicateCol_mulVec]
  exact congrArg _ (mat_gaussCircuit ..)

theorem mat_transform (h : x.Valid) : (transform h.tools.fourier).mat = x.after :=
  mat_transform_of (ByBits.mat_fourierTransform _)

/-- The output of the printed circuit, when the oracle is the box `β`. -/
theorem isRun_circuit {a o : ℕ} (h : x.Valid) (inp : RatVector n → Fin a → Bool)
    (rd : RatVector n → (Fin o → Bool) → Coef n) (β : HBox a o) {K}
    (law : (h.tools.circuit x.handed ((Plug.single β).socket a o) inp rd).HasLaw (W := β.W) β.adv K) :
    x.IsRun (fun y => (β.law (inp y)).map (rd y)) (K.map x.recover) := by
  have : Nonempty β.W := ⟨β.zero⟩
  have dilates := β.dilates (fun t => inp (x.target t)) fun t => rd (x.target t)
  have first : (h.tools.before x.handed ⨾ map (·, fun _ : Fin o => false)).mat =
      funMatrix (·, fun _ => false) * replicateCol Unit x.before := by rw [mat_seq, mat_map, mat_before]
  have printed := β.hasLaw_erasing (fun r : x.Regs => inp (x.target r.second)) (U := x.after)
    (u := uncompute fun t => rd (x.target t)) (B := replicateCol Unit x.before) (p := ()) first
    ((mat_tidy _).trans (mat_writes _ (·.1.first))) (mat_transform h) h.isometry_before (uncompute_injective _)
    Query.after_unitary Short.second
  exact ⟨_, _, _, inferInstance, _, _, _, dilates, (congrArg _ (law.unique printed)).trans (PMF.map_comp ..)⟩

end

/-! ## Compilation -/

section
variable {Γ : Ctx} {n l w a o : Γ.ι → ℕ} {J : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
  (hΓ : (QCtx.of Γ).Ok) (hn : PolyU Γ n) (hl : PolyU Γ l)
include hΓ hn hl

theorem qStg_attached {start : ∀ i, Staged Unit (Words (n i) (w i) × J i)} (h : QStg (.of Γ) False ⊤ ⊤ start) :
    QStg (.of Γ) False ⊤ ⊤ fun i => attached (N := Spare) (l i) (start i) :=
  have first : (QCtx.of Γ).Reg _ := h.tgt.small
  h.seq (.cleaned <| .writesCopy (.injection (f := fun i => attach (N := Spare) (l i)) (fun _ r => r.1.1)
    (fun _ _ => rfl) (poly_attach hl.weaken .var) Poly.var.fst.fst
    (hB := (first.prod (.words hn.bd hl)).prod (ByBits.reg_anc _))) Poly.var.fst.snd)

theorem qStg_transform_of {rev : Prop} {q : Γ.ι → ℕ} (hq : PolyU Γ q)
    (first : (QCtx.of Γ).Reg fun i => Words (n i) (w i) × J i) : QStg (.of Γ) rev ⊤ ⊤ fun i =>
      transform (w := w i) (J := J i) (ByBits.fourierTransform (q i) (l i) (Fin (n i))) := by
  have moved := (ByBits.stg_fourierTransform (Q := .of Γ) (rev := rev) hΓ hq hl (.fin hn)).after_all first
  exact .through (.bijection (fun _ r => ((r.1, r.2.1), r.2.2))
    (hA := (first.prod (.words hn.bd hl)).prod (ByBits.reg_anc _)) (hB := moved.src.small)) moved

omit hn in
/-- The circuit is a template with one call, one inverse call and one copy of the advice. -/
theorem hCalls_circuitOf [HMode] (hw : PolyU Γ w) (ha : PolyU Γ a) (ho : PolyU Γ o)
    {before : ∀ i, Staged Unit (Regs (n i) (l i) (w i) (J i) Spare)} (first : QStg (.of Γ) False ⊤ ⊤ before)
    {F : ∀ i, Staged (Words (n i) (l i) × Spare) (Words (n i) (l i) × Spare)}
    (last : QStg (.of Γ) False ⊤ ⊤ fun i => transform (w := w i) (J := J i) (F i))
    {inp : ∀ i, Words (n i) (l i) → Fin (a i) → Bool} {rd : ∀ i, Words (n i) (l i) → (Fin (o i) → Bool) → Coef (n i)}
    (second : (QCtx.of Γ).Reg fun i => Words (n i) (l i))
    (hinp : Poly (Γ.all fun i => Words (n i) (l i)) fun p => inp p.1 p.2.1)
    (hrd : Poly ((Γ.all fun i => Words (n i) (l i)).all fun p => Fin (o p.1) → Bool) fun p => rd p.1.1 p.1.2.1 p.2.1) :
    HCalls (.of Γ) a o (fun _ => 8) (fun _ => 2) (fun _ => 1) ⊤
      fun 𝓑 i => circuitOf (before i) (F i) (𝓑.socket (a i) (o i)) (inp i) (rd i) := by
  let R i := Regs (n i) (l i) (w i) (J i) Spare
  have regs : (QCtx.of Γ).Reg R := first.tgt.small
  have answer : (QCtx.of Γ).Reg fun i => Fin (o i) → Bool := .pi (.fin ho) .bool
  have both : (QCtx.of Γ).Occ (fun i => R i × (Fin (o i) → Bool)) ⊤ := .of_small (regs.prod answer)
  have start := first.seq (.injection (f := fun i r => (r, fun _ : Fin (o i) => false)) fun _ => Prod.fst)
  have input := hinp.atExt (f := inp) (Poly.var (α := R) (P := ⊤)).fst.snd fun _ => trivial
  have moves := polys_uncompute (Q := .of Γ) (J := J) (N := fun _ => Spare) hΓ hl hw (out := rd) hrd
  have update := (QStg.injection (Q := .of Γ) (A := fun i => R i × (Fin (o i) → Bool))
    (f := fun i p => (uncompute (rd i) p.1 p.2, p.2)) (fun i p => (restore (rd i) p.1 p.2, p.2))
    (fun _ _ => Prod.ext (restore_uncompute ..) rfl) (moves _).1 (moves _).2 hΓ both.small both.small).writes
      (v := fun _ p => p.1.first) [false, false, false, false] fun _ _ _ => rfl
  exact .erasing ha ho (.of_small regs) (.small start) input (.small update.tidy)
    (.small (last.before_all answer).fromClean) (.of_small regs) Poly.var.fst.snd (.of_small second)

end

section
variable {Γ : Ctx} {Ξ : Γ.ι → Type} {n : Γ.ι → ℕ} {x : ∀ i, Query (n i) (Ξ i)}

theorem poly_target (hR : Poly Γ fun i => (x i).modulus) (hD : Poly Γ fun i => dualB (x i).B)
    {t : ∀ i, Words (n i) (x i).log} (ht : Poly Γ t) : Poly Γ fun i => (x i).target (t i) := by
  have := hD.enum_of_matrix
  poly [Query.target]

theorem polyU_log_of_modulus (hR : Poly Γ fun i => (x i).modulus) : PolyU Γ fun i => (x i).log :=
  hR.un_log2.congr fun _ => congrArg UnaryNumber.mk Nat.log2_two_pow

section
variable (hx : Poly Γ fun i => (x i).head)
include hx

theorem reg_second : (QCtx.of Γ).Reg fun i => Words (n i) (x i).log := .words (polyU_rank hx).bd (polyU_log hx)

theorem small_input : Small Γ (fun i => RatVector (n i)) fun i => (x i).Input :=
  have dual := poly_dualB (head_parts hx).1
  (Small.image (f := fun i t => (x i).target t) (reg_second hx)
    (poly_target (poly_modulus hx).weaken dual.weaken .var)).mono
      fun _ _ ⟨a, e⟩ => ⟨_, trivial, e.trans (Query.residue_eq a)⟩

/-- The inverse of the basis of `L*/R` is `R Bᵀ`. -/
theorem poly_fineBasis_inv (valid : ∀ i, (x i).Valid) (hR : Poly Γ fun i => (x i).modulus) :
    Poly Γ fun i => (x i).fineBasis⁻¹ := by
  have hB := (head_parts hx).1
  have := hB.enum_of_matrix
  have scaled : Poly Γ fun i => ((x i).modulus : ℚ) • (x i).Bᵀ := by poly
  exact scaled.congr fun i => (valid i).fineBasis_inv.symm

theorem poly_prepared (valid : ∀ i, (x i).Valid) (handed : Poly Γ fun i => (x i).handed) :
    Poly Γ fun i => (x i).prepared := by
  have hw := (head_parts hx).2.1
  have scale := handed.snd.fst
  have reduced := handed.snd.snd.snd
  have hn := reduced.enum_of_matrix
  have fine := poly_fineBasis_inv hx valid handed.fst.fst
  have scaled : Poly Γ fun i => ((x i).fineBasis.den : ℚ)⁻¹ • (x i).fineBasis⁻¹ := by poly
  have inverse : Poly Γ fun i => (x i).handed.scaled⁻¹ :=
    scaled.congr fun i => (Matrix.inv_smul_of_ne (mod_cast (x i).fineBasis.den_ne_zero) _).symm
  have width : Poly Γ fun i => ((x i).fineBasis.den : ℚ) ^ 2 * (1 / (4 * (x i).w)) := by poly
  have bits : PolyU Γ fun i => (x i).bits := by
    simp only [Query.bits]
    exact (width.mk (reduced.mk inverse)).un_leafCount
  exact (inverse.mk (.matrix_inv reduced)).mk (width.mk bits)

end

variable (Γ x) in
/-- What the writer of the circuit reads. -/
structure Query.Known : Prop where
  head : Poly Γ fun i => (x i).head
  handed : Poly Γ fun i => (x i).handed
  prepared : Poly Γ fun i => (x i).prepared

local_rules [le] Query.Known

namespace Query.Known

variable (h : Query.Known Γ x)
include h

theorem rank : PolyU Γ n := polyU_rank h.head

theorem modulus : Poly Γ fun i => (x i).modulus := h.handed.fst.fst

private theorem bits : PolyU Γ fun i => (x i).bits := h.prepared.snd.snd

theorem log : PolyU Γ fun i => (x i).log := polyU_log_of_modulus h.modulus

theorem width : PolyU Γ fun i => (x i).width := by
  have := h.rank
  have := h.bits
  poly [Query.width, coefBits, lineBits]

theorem target {t : ∀ i, Words (n i) (x i).log} (ht : Poly Γ t) : Poly Γ fun i => (x i).target (t i) :=
  poly_target h.modulus h.handed.fst.snd.fst ht

private theorem acc : PolyU Γ fun i => (x i).acc := by
  simp only [Query.acc]
  exact ((head_parts h.head).2.2.un_add h.log.toPoly.un_size).un_add (.const (UnaryNumber.mk 6))

variable (valid : ∀ i, (x i).Valid)
include valid

variable (hΓ : (QCtx.of Γ).Ok)
include hΓ

theorem qStg_fine : QStg (.of Γ) False ⊤ ⊤ fun i =>
    coordCircuit (lineCircuit _ (x i).bits (lineSum (n i) (x i).bits ((x i).fineBasis.den ^ 2 * (1 / (4 * (x i).w)))))
      (x i).fineBasis (x i).reduced (1 / (4 * (x i).w)) :=
  (qStg_gaussCircuit (Q := .of Γ) hΓ h.rank h.bits h.handed.snd.snd.fst h.prepared.fst.fst h.handed.snd.snd.snd
    h.prepared.fst.snd h.prepared.snd.fst (fun i => wide_scaled (valid i).pos (valid i).isBasis_fine (valid i).wide)
    fun _ => Query.fits :)

theorem reg_fine : (QCtx.of Γ).Reg fun i => Words (n i) (x i).width × Junk (n i) (x i).bits :=
  (h.qStg_fine valid hΓ).tgt.small

theorem qStg_before : QStg (.of Γ) False ⊤ ⊤ fun i => (valid i).tools.before (x i).handed :=
  qStg_attached hΓ h.rank h.log (h.qStg_fine valid hΓ)

theorem qStg_transform {rev : Prop} : QStg (.of Γ) rev ⊤ ⊤ fun i =>
    transform (w := (x i).width) (J := Junk (n i) (x i).bits) (valid i).tools.fourier :=
  qStg_transform_of hΓ h.rank h.log h.acc (h.reg_fine valid hΓ)

@[inherit_doc hCalls_circuitOf]
theorem hCalls_circuit [HMode] {a o : Γ.ι → ℕ} (ha : PolyU Γ a) (ho : PolyU Γ o)
    {inp : ∀ i, RatVector (n i) → Fin (a i) → Bool} {rd : ∀ i, RatVector (n i) → (Fin (o i) → Bool) → Coef (n i)}
    (hinp : Poly (Γ.ext _ fun i => (x i).Input) fun p => inp p.1 p.2.1)
    (hrd : Poly ((Γ.ext _ fun i => (x i).Input).all fun p => Fin (o p.1) → Bool) fun p => rd p.1.1 p.1.2.1 p.2.1) :
    HCalls (.of Γ) a o (fun _ => 8) (fun _ => 2) (fun _ => 1) ⊤
      fun 𝓑 i => (valid i).tools.circuit (x i).handed (𝓑.socket (a i) (o i)) (inp i) (rd i) := by
  have le := Ctx.Le.refl.ext.cut (P := fun i => (x i).Input) ((h.le Ctx.Le.refl.ext).target .var)
    fun j : ((QCtx.of Γ).on fun i => Words (n i) (x i).log).ι => Query.input_target j.2.1
  exact hCalls_circuitOf hΓ h.log h.width ha ho (h.qStg_before valid hΓ) (h.qStg_transform valid hΓ)
    (reg_second h.head) (hinp.le le) (hrd.le le.all)

end Query.Known

end

/-! ## Theorem 3.1 with its quantum steps -/

theorem asks_dgs {n m q k κ : ℕ} {a w : ℚ} {B : RatMatrix n n} [NeZero q] (hn : 1 ≤ n) (ha : 0 < a) (hw : 0 < w) {ans x}
    (h : (dgs m q k κ a B w).Asked ans x) : x.B = B ∧ 0 < x.w :=
  have ⟨e, _, _, _, _, e'⟩ := dgs_asked h; ⟨e, e' ▸ width_pos hn ha hw _⟩

/-- The output is that of a quantum step at the width `√w`. -/
theorem out_dgs {n m q k κ : ℕ} {a w : ℚ} {B : RatMatrix n n} (hn : 1 ≤ n) {c}
    (h : (dgs m q k κ a B w).CanReturn Query.Output c) :
    Query.Output (Ξ := Unit) ⟨B, w, κ, ()⟩ c := by
  obtain ⟨j, e⟩ : ∃ j, 3 * n = j + 1 := ⟨3 * n - 1, by omega⟩
  simp only [dgs_eq, e, Process.iter, bind_eq, pure_eq, out_bind, out_ret] at h
  obtain ⟨_, -, l, ⟨ξ, -, hl⟩, rfl⟩ := h
  cases l with
  | nil => exact fun i => by simp
  | cons c l =>
    have := out_query.1 ((out_times hl).2 c (by simp))
    rwa [Nat.add_sub_cancel, Nat.sub_self, width, pow_zero, mul_one] at this

/-- `O (B, w)` is the law of `t B w`, whose quantum steps for `L(B)` use the decoder `C B`. -/
@[expose] def Stepped {n : ℕ} {Ξ : Type} (C : RatMatrix n n → Ξ → RatVector n → PMF (Coef n))
    (t : RatMatrix n n → ℚ → Process (stepSig n Ξ) (Coef n)) (O : RatMatrix n n × ℚ → PMF (Coef n)) : Prop :=
  ∃ K, (∀ B, HasIndependentColumns B → IsStep (fun x => x.B = B ∧ 0 < x.w) (C B) K) ∧ O = fun x => (t x.1 x.2).call K

/-- `O` gives the laws of the algorithm of Theorem 3.1 with the solver `W`. -/
abbrev DgsLaw {n m q p : ℕ} (k κ : ℕ) (a : ℚ) (W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF (Option (Secret n q))) :
    (RatMatrix n n × ℚ → PMF (Coef n)) → Prop :=
  Stepped (fun B ξ y => (decoder m q p k κ a B ξ y).call W) (dgs m q k κ a)

/-- Reg09 Theorem 3.1, the law of the output. -/
theorem DgsLaw.samplesSmooth {n m q p k κ : ℕ} [NeZero q] {a : ℚ} {W O}
    (law : DgsLaw (n := n) (m := m) (q := q) (p := p) k κ a W O) (hn : 1 ≤ n) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    (h1 : a ≤ 1) (hq : 2 * √n < a * q) (hW : Solves a W) : SamplesSmooth a ε (dgsErr n m k κ ε) O := by
  obtain ⟨K, steps, rfl⟩ := law
  intro B w h hr
  have hw : (0 : ℝ) < w := sqrt_pos.1 (hr.trans_le' (by have := Euclid.eta_nonneg ε (latticeOf B); positivity))
  exact dgs_spec ha h1 hq hW h hn hε hr (steps B h) fun _ _ _ _ => ⟨rfl, width_pos hn ha (mod_cast hw) _⟩

end QL.Reg09
