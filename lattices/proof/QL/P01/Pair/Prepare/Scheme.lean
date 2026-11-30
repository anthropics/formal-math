/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Prepare.Law
public import QL.Quantum.Built.Prepare.Klein
import QL.Algo.Lattice.Rat.Sizes
import QL.Lattice.Reduce.Gram.Size
import QL.Quantum.Stages.Rules.Forms
import QL.Num.Logs.Basic
import QL.LinAlg.Form.Rational
import QL.LinAlg.Positive.Spectral
import QL.Num.ZMod.Basic

/-! # Preparation of class states: what Proposition 3.8 and Theorem 34.3 have in common

Gaussian samples `Y`, then `F(Y)` into fresh qubits, then `F'(F(Y))` is subtracted from the registers of `Y`. -/

public section

namespace QL.Pair

open Crypto Crypto.Quantum Matrix QL.Ket Real
open Sieve (Representation Hides permRep)
open scoped Pointwise ComplexOrder

/-! ## The amplitudes of the class state -/

namespace ClassData

variable {ι V Λ : Type} [Fintype ι] [AddCommGroup V] [DecidableEq Λ] {r ν : ℕ} {S : Matrix ι ι ℚ}
  {L : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {ψ : L →ₗ[ℤ] V} {sSq : ℚ} {sStar : ℝ} (h : ClassData L S √sSq sStar r ν)
include h

private theorem sSq_pos : 0 < sSq := Rat.cast_pos.1 (sqrt_pos.1 h.s_pos)

/-- The Gaussian weights `∏ j, ρ_s(y_j)` are proportional to the `𝒟(Y)`, and `Z` is the same multiple of `𝒟(𝒴)`. -/
private theorem exists_weight_eq : ∃ mass : ℝ, 0 < mass ∧
    (∀ Y : Fin ν → L,
      ∏ j, exp (-π * (quad S (vecs Y j) : ℚ) / √sSq ^ 2) = mass * (PMF.pi fun _ => law S L sSq).real Y) ∧
    classNorm L S √sSq sStar r ν = mass * (PMF.pi fun _ => law S L sSq).prob (tuples L S sStar ν) := by
  have := h.lat
  obtain ⟨e, he⟩ := exists_isBasis (L := L) h.card
  have summable := gaussSummable_law h.posDef he h.sSq_pos
  have mass_pos := pow_pos (gaussianSum_pos summable) ν
  have weight (Y : Fin ν → L) : ∏ j, exp (-π * (quad S (vecs Y j) : ℚ) / √sSq ^ 2) =
      gaussianSum (fun y : L => (quad S y : ℚ) / sSq) ^ ν * (PMF.pi fun _ => law S L sSq).real Y := by
    simp only [PMF.real_pi, law, gaussianLaw_real summable, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      mul_div_cancel₀ _ mass_pos.ne', sq_sqrt (Rat.cast_nonneg.2 h.sSq_pos.le), mul_div_assoc]
  refine ⟨_, mass_pos, weight, ?_⟩
  rw [h.classNorm_eq_sum, finsum_mem_congr rfl fun Y _ => weight Y, ← mul_finsum_mem, PMF.pr_eq_finsum _ h.finite]

private theorem pr_tuples_pos : 0 < (PMF.pi fun _ : Fin ν => law S L sSq).prob (tuples L S sStar ν) := by
  obtain ⟨mass, mass_pos, -, norm_eq⟩ := h.exists_weight_eq
  exact pos_of_mul_pos_right (norm_eq ▸ h.finite_support.2) mass_pos.le

/-- (3.1) with the conditional probabilities `𝒟(Y) / 𝒟(𝒴)`. -/
private theorem classState_eq_sum_law (enc : Label V r ν → Λ) : classState S Ω √sSq sStar ψ enc =
    ∑ Y ∈ h.finite.toFinset, (√((PMF.pi fun _ => law S L sSq).real Y /
      (PMF.pi fun _ => law S L sSq).prob (tuples L S sStar ν)) : ℂ) • ket (enc (label S Ω ψ (split r Y))) := by
  obtain ⟨mass, mass_pos, weight, norm_eq⟩ := h.exists_weight_eq
  rw [h.classState_eq_sum, finsum_mem_eq_finite_toFinset_sum _ h.finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [smul_smul, ← sqrt_prod _ fun _ _ => (exp_pos _).le, weight, norm_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_eq_div, ← sqrt_div' _ (mul_pos mass_pos h.pr_tuples_pos).le, mul_div_mul_left _ _ mass_pos.ne']

variable {enc : Label V r ν → Λ}

private theorem classState_nonneg : 0 ≤ classState S Ω √sSq sStar ψ enc := by
  rw [h.classState_eq_sum_law]
  refine Finset.sum_nonneg fun Y _ => smul_nonneg (Complex.zero_le_real.2 (sqrt_nonneg _)) ?_
  exact Pi.single_nonneg.2 zero_le_one

variable (inj : (tuples L S sStar ν).InjOn fun Y => enc (label S Ω ψ (split r Y)))
include inj

/-- Proofs of Proposition 3.8 and Theorem 34.3, first paragraph: the squared amplitudes of `Θ` are the conditional
probabilities `𝒟(Y) / 𝒟(𝒴)`, for `Y ∈ 𝒴`, in a register in which `F` is injective on `𝒴`; the other amplitudes vanish
(`ClassData.classState_eq_zero`). -/
theorem norm_sq_classState {Y : Fin ν → L} (hY : Y ∈ tuples L S sStar ν) :
    ‖classState S Ω √sSq sStar ψ enc (enc (label S Ω ψ (split r Y)))‖ ^ 2 =
      (∏ j, (law S L sSq).real (Y j)) / (PMF.pi fun _ : Fin ν => law S L sSq).prob (tuples L S sStar ν) := by
  have distinct (Y') (hY' : Y' ∈ h.finite.toFinset) (ne : Y' ≠ Y) :
      enc (label S Ω ψ (split r Y)) ≠ enc (label S Ω ψ (split r Y')) :=
    inj.ne hY (h.finite.mem_toFinset.1 hY') ne.symm
  rw [h.classState_eq_sum_law, Finset.sum_apply, Finset.sum_eq_single_of_mem Y (h.finite.mem_toFinset.2 hY)
    fun Y' hY' ne => by simp [distinct Y' hY' ne]]
  simp [sq_sqrt (div_nonneg (PMF.real_nonneg ..) h.pr_tuples_pos.le), ← PMF.real_pi]

/-- Proof of Proposition 3.8, Step 3: the coefficient of `|F(Y)⟩` in `Θ` is `(𝒟(Y) / 𝒟(𝒴))^(1/2)` for `Y ∈ 𝒴`. -/
private theorem re_classState {Y : Fin ν → L} (hY : Y ∈ tuples L S sStar ν) :
    (classState S Ω √sSq sStar ψ enc (enc (label S Ω ψ (split r Y)))).re = √((PMF.pi fun _ => law S L sSq).real Y /
      (PMF.pi fun _ : Fin ν => law S L sSq).prob (tuples L S sStar ν)) := by
  rw [PMF.real_pi, ← h.norm_sq_classState inj hY, sqrt_sq (norm_nonneg _), Complex.re_eq_norm]
  exact h.classState_nonneg _

variable {Z : Type} [Fintype Λ] [Fintype Z] [DecidableEq Z] {z₀ : Z} {Ξ : Λ × Z → ℂ}

/-- Proof of Proposition 3.8, Step 3: `⟨Θ ⊗ |0⟩, Ξ⟩ ≥ 𝒟(𝒴 ∩ 𝒴') 𝒟(𝒴)^(-1/2) ≥ 𝒟(𝒴 ∩ 𝒴')`, if no coefficient of `Ξ` is
negative and that of `|F(Y)⟩ |0⟩` is `𝒟(Y)^(1/2)` for `Y ∈ 𝒴 ∩ 𝒴'`. -/
private theorem pr_le_braket (nonneg : 0 ≤ Ξ) {good : Set (Fin ν → L)} (hΞ : ∀ Y ∈ tuples L S sStar ν ∩ good,
    Ξ (enc (label S Ω ψ (split r Y)), z₀) = √((PMF.pi fun _ => law S L sSq).real Y)) :
    (PMF.pi fun _ => law S L sSq).prob (tuples L S sStar ν ∩ good) ≤
      (braket (tensorOfTwo (classState S Ω √sSq sStar ψ enc) (ket z₀)) Ξ).re := by
  classical
  have total_pos := h.pr_tuples_pos
  have coeff := fun Y => h.re_classState inj (Y := Y)
  have Θ_nonneg (l) := Complex.nonneg_iff.1 (h.classState_nonneg (Ω := Ω) (ψ := ψ) (enc := enc) l)
  set Θ := classState S Ω √sSq sStar ψ enc
  set F := fun Y : Fin ν → L => enc (label S Ω ψ (split r Y))
  set 𝒟 := PMF.pi fun _ : Fin ν => law S L sSq
  set total := 𝒟.prob (tuples L S sStar ν)
  set terms := h.finite.toFinset.filter (· ∈ good)
  have mem_terms {Y} : Y ∈ terms ↔ Y ∈ tuples L S sStar ν ∩ good := by simp [terms]
  have root_le : √total ≤ 1 := sqrt_le_one.2 (𝒟.pr_le_one _)
  calc 𝒟.prob (tuples L S sStar ν ∩ good) ≤ 𝒟.prob (tuples L S sStar ν ∩ good) / √total :=
        le_div_self (𝒟.pr_nonneg _) (sqrt_pos.2 total_pos) root_le
    _ = ∑ Y ∈ terms, 𝒟.real Y / √total := by
        rw [← Finset.sum_div, ← PMF.pr_finset, Set.ext fun _ => Finset.mem_coe.trans mem_terms]
    _ = ∑ Y ∈ terms, (Θ (F Y)).re * (Ξ (F Y, z₀)).re := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [coeff Y (mem_terms.1 hY).1, hΞ Y (mem_terms.1 hY), Complex.ofReal_re, sqrt_div' _ total_pos.le,
          div_mul_eq_mul_div, mul_self_sqrt (𝒟.real_nonneg Y)]
    _ = ∑ l ∈ terms.image F, (Θ l).re * (Ξ (l, z₀)).re := by
        rw [Finset.sum_image (inj.mono fun Y hY => (mem_terms.1 hY).1)]
    _ ≤ ∑ l, (Θ l).re * (Ξ (l, z₀)).re :=
        Finset.sum_le_univ_sum_of_nonneg fun l => mul_nonneg (Θ_nonneg l).1 (Complex.nonneg_iff.1 (nonneg _)).1
    _ = _ := by
        simp [braket, dotProduct, tensorOfTwo_apply, Fintype.sum_prod_type, Pi.single_apply,
          apply_ite, fun l => (Θ_nonneg l).2.symm]

end ClassData

/-! ## The scheme, its registers and its state -/

private theorem funMatrix_mulVec_nonneg {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) {φ : A → ℂ}
    (hφ : 0 ≤ φ) : 0 ≤ funMatrix f *ᵥ φ := by
  refine fun b => Finset.sum_nonneg fun a _ => mul_nonneg ?_ (hφ a)
  simp only [funMatrix_apply]
  split <;> simp

/-- A value that is written beside the register with the help of intermediate results. -/
theorem mat_computing_writes {K A B : Type} [Enc K] [Enc A] [Enc B] [DecidableEq (B × A)] (v : A → K) (f : K → A → B) :
    (Staged.computing v (fun x => v x.2) fun k => .writes (fun a => (f k a, a)) (·.1)).mat =
      funMatrix fun a => (f (v a) a, a) := by
  ext b a
  rw [Staged.mat_computing fun b ne => ?_, Staged.mat_writes]
  · rfl
  · rw [Staged.mat_writes, funMatrix_apply, ite_ne_right_iff] at ne
    exact congrArg (fun x => v x.2) ne.1

/-- The data of a preparation: the class state, the coordinates in the registers, and the function `F'`. -/
structure Scheme (ι V : Type) [AddCommGroup V] (r ν : ℕ) : Type where
  /-- the Gram matrix -/
  S : Matrix ι ι ℚ
  /-- the lattice -/
  L : Submodule ℤ (ι → ℚ)
  /-- `Ω` -/
  Ω : EndStr ι
  /-- the level structure -/
  ψ : L →ₗ[ℤ] V
  /-- `s²` -/
  sSq : ℚ
  /-- `s_*` -/
  sStar : ℝ
  /-- the basis in which the samples are stored -/
  e : Fin r → ι → ℚ
  /-- the basis in which the representatives of classes are stored -/
  base : Fin r → ι → ℚ
  /-- the coordinates of the representative of a class -/
  code : V → Fin r → ℤ
  /-- `F'` on strings other than `⋆` -/
  recover : Label V r ν → Fin ν → ι → ℚ

namespace Scheme

variable {ι V : Type} [AddCommGroup V] {r ν w : ℕ} (P : Scheme ι V r ν)

/-- The string that represents a basis state. -/
@[expose] def string (l : Label V r ν) : Str r ν := (fun i => P.code (l.cls i), l.gram, l.grams, l.hnf)

/-- What the registers need. -/
structure Ok : Prop where
  posDef : P.S.PosDef
  lat : P.L.IsLattice ℚ
  finite : Finite V
  mem_e : ∀ i, P.e i ∈ P.L
  mem_base : ∀ i, P.base i ∈ P.L
  decode : ∀ a (y : P.L), y = latticePoint P.base (P.code a) → P.ψ y = a

namespace Ok

variable {P} (h : P.Ok)

private theorem latticePoint_mem {e : Fin r → ι → ℚ} (he : ∀ i, e i ∈ P.L) (z : Fin r → ℤ) : latticePoint e z ∈ P.L :=
  Submodule.span_le.2 (Set.range_subset_iff.2 he) (mem_span_iff_latticePoint.2 ⟨z, rfl⟩)

/-- The vector with the coordinates `z` in the basis `(e_i)`. -/
@[expose] noncomputable def vec (z : Fin r → ℤ) : P.L := ⟨latticePoint P.e z, by exact latticePoint_mem h.mem_e z⟩

/-- The representative with the code `c`. -/
@[expose] noncomputable def lift (c : Fin r → ℤ) : P.L :=
  ⟨latticePoint P.base c, by exact latticePoint_mem h.mem_base c⟩

theorem ψ_lift (a : V) : P.ψ (h.lift (P.code a)) = a := h.decode a _ rfl

include h in
theorem string_injective : P.string.Injective := by
  intro l l' same
  obtain ⟨codes, gram, grams, hnf⟩ := by simpa only [string, Prod.mk.injEq] using same
  refine Label.ext (funext fun i => ?_) gram grams hnf
  rw [← h.ψ_lift (l.cls i), congrFun codes i, h.ψ_lift]

end Ok

variable [Fintype ι]

/-- `𝒴` -/
abbrev tuples : Set (Fin ν → P.L) := Pair.tuples P.L P.S P.sStar ν

/-- The basis states whose entries `𝗀` and `T` occur. -/
abbrev occurring : Set (Label V r ν) := Pair.occurring V P.L P.S P.Ω P.sStar r ν

/-- The basis state of `(B_Y, T_Y)`. -/
noncomputable abbrev labelOf (Y : Fin ν → P.L) : Label V r ν := label P.S P.Ω P.ψ (split r Y)

/-- `𝒟(Y) = ∏ j, 𝒟_{L,s}(y_j)` -/
noncomputable abbrev samples : PMF (Fin ν → P.L) := PMF.pi fun _ => law P.S P.L P.sSq

/-- These basis states, represented by their strings. -/
@[expose] def Occ : Type := P.occurring

noncomputable instance : Enc P.Occ := ⟨fun l => enc (P.string l.1)⟩

/-- What the state needs. -/
structure Good : Prop extends P.Ok where
  data : ClassData P.L P.S √P.sSq P.sStar r ν
  basis : IsBasis P.e P.L ℚ
  four : kernel P.ψ ≤ (4 : ℤ) • P.L
  /-- by Theorem 3.5, or by Lemma 33.6 and Proposition 2.1 -/
  distinct : (pairs P.L r ν).InjOn (label P.S P.Ω P.ψ)

variable {P}

namespace Ok

/-- The register of the class state: the basis states that occur, and `⋆`. -/
@[expose] def Store (_h : P.Ok) : Type := Option P.Occ

variable (h : P.Ok)

noncomputable instance : Fintype h.Store :=
  have := h.lat
  have := h.finite
  have : Fintype P.occurring := (finite_occurring h.posDef).fintype
  inferInstanceAs (Fintype (Option P.occurring))

noncomputable instance : DecidableEq h.Store := Classical.decEq _

instance : Nonempty h.Store := ⟨none⟩

/-- `Aut V` acts on the first entry and fixes `⋆`. -/
instance : MulAction (V ≃ₗ[ℤ] V) h.Store where
  smul γ := Option.map fun l => ⟨γ • l.1, smul_mem_occurring.2 l.2⟩
  one_smul _ := (Option.map_congr fun l _ => Subtype.ext (one_smul _ l.1)).trans Option.map_id'
  mul_smul x y _ := (Option.map_congr fun l _ => Subtype.ext (mul_smul x y l.1)).trans (Option.map_map ..).symm

noncomputable instance : Enc h.Store := inferInstanceAs (Enc (Option P.Occ))

instance : Enc.Injective h.Store :=
  have : Enc.Injective P.Occ := ⟨fun _ _ same => Subtype.ext (h.string_injective (Enc.Injective.inj same))⟩
  inferInstanceAs (Enc.Injective (Option P.Occ))

open Classical in
/-- A basis state as a content of the register. -/
@[expose] noncomputable def store (l : Label V r ν) : h.Store := if hl : l ∈ P.occurring then some ⟨l, hl⟩ else none

theorem store_of_mem {l : Label V r ν} (hl : l ∈ P.occurring) : h.store l = some ⟨l, hl⟩ := dite_eq_left hl

theorem stores_store : Stores (.id _) P.occurring h.store where
  injOn l hl l' hl' same := by
    rw [h.store_of_mem hl, h.store_of_mem hl'] at same
    exact congrArg Subtype.val (Option.some.inj same)
  smul x l hl := by
    rw [h.store_of_mem hl, h.store_of_mem (smul_mem_occurring.2 hl)]
    rfl

open Classical in
/-- `F(Y)`: the three entries for `Y ∈ 𝒴`, and `⋆` for other `Y`. -/
@[expose] noncomputable def toStore (Y : Fin ν → P.L) : h.Store :=
  if hY : Y ∈ P.tuples then some ⟨P.labelOf Y, Y, hY, rfl, rfl, rfl⟩ else none

theorem toStore_of_mem {Y : Fin ν → P.L} (hY : Y ∈ P.tuples) :
    h.toStore Y = some ⟨P.labelOf Y, Y, hY, rfl, rfl, rfl⟩ := dite_eq_left hY

theorem toStore_of_notMem {Y : Fin ν → P.L} (hY : Y ∉ P.tuples) : h.toStore Y = none := dite_eq_right hY

variable {h} in
/-- `F'` -/
@[expose] noncomputable def ofStore : h.Store → Fin ν → ι → ℚ
  | none => 0
  | some l => P.recover l.1

/-- `F` and `F'` in coordinates. -/
@[expose] noncomputable def forward (z : Fin ν → Fin r → ℤ) : h.Store := h.toStore fun j => h.vec (z j)

@[inherit_doc forward, expose] noncomputable def backward (l : h.Store) (j : Fin ν) : Fin r → ℤ :=
  intSolve P.e (ofStore l j)

variable {h} in
/-- The string, or `⋆`, that the register holds. -/
@[expose] def toStr : h.Store → Option (Str r ν) := Option.map fun l => P.string l.1

theorem toStr_injective : (toStr (h := h)).Injective :=
  Option.map_injective fun _ _ same => Subtype.ext (h.string_injective same)

theorem enc_toStr (l : h.Store) : enc (toStr l) = enc l := by cases l <;> rfl

section
variable {red next : (Fin r → ℤ) → Fin r → ℤ} {γ : V ≃ₗ[ℤ] V}

/-- `U_γ` on strings: `red` fixes the codes of classes only, and `next` maps the code of `a` to that of `γ a`. -/
abbrev moveBy (red next : (Fin r → ℤ) → Fin r → ℤ) : Option (Str r ν) → Option (Str r ν) :=
  Option.map fun s => if ∀ i, red (s.1 i) = s.1 i then (fun i => next (s.1 i), s.2) else s

variable (fix : ∀ a, red (P.code a) = P.code a) (move : ∀ a, next (P.code a) = P.code (γ a))
include fix move

theorem moveBy_toStr (l : h.Store) : moveBy red next (toStr l) = toStr (γ • l) := by
  obtain _ | l := l
  · rfl
  exact congrArg some ((ite_eq_left fun i => fix _).trans (Prod.ext (funext fun i => move _) rfl))

/-- It extends the action on the register, as a string that represents no basis state is not moved to one that does. -/
theorem along_moveBy (code : ∀ c, ∃ a, red c = P.code a) :
    (Staged.writes (fun l : h.Store => γ • l) id).Along toStr toStr (.writes (moveBy red next) id) := by
  refine .writes h.toStr_injective h.toStr_injective (h.moveBy_toStr fix move) ?_ h.enc_toStr
  rintro (_ | s) hs
  · exact ⟨none, rfl⟩
  rw [moveBy, Option.map_some] at hs
  split_ifs at hs with codes
  · obtain ⟨_ | ⟨l, occurs⟩, same⟩ := hs
    · cases same
    choose a ha using code
    exact ⟨some ⟨{ l with cls i := a (s.1 i) }, occurs⟩, congrArg some
      (Prod.ext (funext fun i => (ha _).symm.trans (codes i)) (congrArg Prod.snd (Option.some.inj same) :))⟩
  · exact hs

end

/-- The register of the circuit: that of the class state, and for each `y_j` its coordinates in the basis `(e_i)`, as
integers of `w` bits, beside the further qubits `A` of the sampler. -/
abbrev Reg (w : ℕ) (A : Type) : Type := h.Store × Samples ν r w A

variable {A : Type}

/-- Compute `F(Y)` into fresh qubits. -/
@[expose] noncomputable def compute (s : Fin ν → (Fin r → ZMod (2 ^ w)) × A) : h.Reg w A :=
  (h.forward fun j i => ((s j).1 i).valMinAbs, s)

/-- Subtract `F'` of the content of the first register from the registers of `Y`. -/
@[expose] noncomputable def subtract (x : h.Reg w A) : h.Reg w A :=
  (x.1, fun j => ((x.2 j).1 - fun i => (h.backward x.1 j i : ZMod (2 ^ w)), (x.2 j).2))

/-- The inverse of `subtract`. -/
@[expose] noncomputable def restore (x : h.Reg w A) : h.Reg w A :=
  (x.1, fun j => ((x.2 j).1 + fun i => (h.backward x.1 j i : ZMod (2 ^ w)), (x.2 j).2))

theorem restore_subtract (x : h.Reg w A) : h.restore (h.subtract x) = x := by
  simp [restore, subtract]

/-- The two steps together: `|Y⟩` is mapped to `|F(Y)⟩ |Y - F'(F(Y))⟩` (proof of 3.8, Step 2; proof of 34.3,
Step 1). -/
@[expose] noncomputable def erase (s : Fin ν → (Fin r → ZMod (2 ^ w)) × A) : h.Reg w A := h.subtract (h.compute s)

theorem erase_injective : (h.erase (w := w) (A := A)).Injective :=
  Function.LeftInverse.injective (g := fun x => (h.restore x).2) fun _ => congrArg Prod.snd (h.restore_subtract _)

/-- The vector whose coordinates a register holds. -/
private noncomputable def read (x : Fin r → ZMod (2 ^ w)) : P.L := h.vec fun i => (x i).valMinAbs

section
variable {Λ W : Type} [Enc Λ] [Enc A] [Enc W] {e : h.Store → Λ} {F : (Fin ν → Fin r → ℤ) → Λ}
  {F' : Λ → W × (Fin ν → Fin r → ℤ)}

/-- The last stage on a larger register `Λ`, in which `e l` stands for `l`. -/
theorem along_subtracting (inj : e.Injective) (same : ∀ l, enc (e l) = enc l)
    (hF' : ∀ l, (F' (e l)).2 = h.backward l) :
    (subtracting (w := w) (A := A) fun l => ((F' (e l)).1, h.backward l)).Along (Prod.map e id) (Prod.map e id)
      (subtracting F') := by
  refine .seq (.onSnd inj Function.injective_id Function.injective_id fun l => ?_)
    (.clean (inj.prodMap Function.injective_id) fun b => congrArg (· ⫶ enc b.2) (same b.1))
  simp only [← hF']
  exact .refl _

/-- `classStagesBy`, where `F(Y)` is computed in one step. -/
@[expose] noncomputable def _root_.QL.Pair.classStages (sampler : Staged Unit ((Fin r → ZMod (2 ^ w)) × A))
    (F : (Fin ν → Fin r → ℤ) → Λ) : (Λ → W × (Fin ν → Fin r → ℤ)) → Staged Unit (Λ × Samples ν r w A) :=
  classStagesBy sampler (.tidy (.writes (fun s => (F s.coords, s)) (·.1)))

/-- `along_subtracting` for the whole circuit. -/
theorem along_classStages (inj : e.Injective) (same : ∀ l, enc (e l) = enc l) (hF : ∀ z, F z = e (h.forward z))
    (hF' : ∀ l, (F' (e l)).2 = h.backward l) (T : Staged Unit ((Fin r → ZMod (2 ^ w)) × A)) :
    (classStages T h.forward fun l => ((F' (e l)).1, h.backward l)).Along id (Prod.map e id) (classStages T F F') :=
  (Staged.Along.refl _).seq ((Staged.Along.refl _).seq (.seq (.tidy (.writes Function.injective_id
    (inj.prodMap Function.injective_id) (fun _ => Prod.ext (hF _) rfl) (fun a _ => ⟨a, rfl⟩) fun b => same b.1)
    (fun _ => rfl) fun b => congrArg (· ⫶ enc b.2) (same b.1)) (h.along_subtracting inj same hF')))

/-- The operator does not depend on the way in which `F(Y)` is computed. -/
theorem _root_.QL.Pair.mat_classStagesBy [DecidableEq (Λ × Samples ν r w A)]
    (T : Staged Unit ((Fin r → ZMod (2 ^ w)) × A)) {C : Staged (Samples ν r w A) (Λ × Samples ν r w A)}
    (hC : C.mat = funMatrix fun s => (F s.coords, s)) :
    (classStagesBy T C F').mat = (classStages T F F').mat := by
  have same : C.mat = (Staged.tidy (.writes (fun s : Samples ν r w A => (F s.coords, s)) (·.1))).mat := by simp [hC]
  simp only [classStages, classStagesBy, Staged.mat, same]

end

variable [DecidableEq A]

/-- The part of the Gaussian state `∑ 𝒟_{L,s}(y)^(1/2) |y⟩ |a₀⟩` that the registers represent. -/
private noncomputable def gauss (w : ℕ) (a₀ : A) : (Fin r → ZMod (2 ^ w)) × A → ℂ :=
  funMatrix (·, a₀) *ᵥ fun x => √((law P.S P.L P.sSq).real (h.read x))

private theorem gauss_apply (a₀ : A) (x : Fin r → ZMod (2 ^ w)) :
    h.gauss w a₀ (x, a₀) = √((law P.S P.L P.sSq).real (h.read x)) :=
  funMatrix_mulVec_apply (Prod.mk_left_injective a₀) _ x

private theorem gauss_nonneg (a₀ : A) : 0 ≤ h.gauss w a₀ :=
  funMatrix_mulVec_nonneg _ fun _ => Complex.zero_le_real.2 (sqrt_nonneg _)

variable [Fintype A]

/-- `ν` copies of the state `φ` of the sampler, then `compute`, then `subtract`. -/
@[expose] noncomputable def stateFrom (φ : (Fin r → ZMod (2 ^ w)) × A → ℂ) : h.Reg w A → ℂ :=
  funMatrix h.subtract *ᵥ funMatrix h.compute *ᵥ tensorOfFamily fun _ => φ

/-- The staged circuit prepares this state. -/
theorem mat_classStages {W : Type} [Enc A] [Enc W] (T : Staged Unit ((Fin r → ZMod (2 ^ w)) × A)) (work : h.Store → W) :
    (fun x => (classStages T h.forward fun l => (work l, h.backward l)).mat x ()) =
      h.stateFrom fun y => T.mat y () := by
  have copies : (tensorOfFamily fun _ y => T.mat y ()) = (Staged.each ν fun _ => T).mat *ᵥ ket fun _ => () := by
    ext
    simp [piKron, tensorOfFamily_apply]
  have subtract : (ctl fun l => funMatrix fun (s : Samples ν r w A) j =>
      ((s j).1 - fun i => (h.backward l j i : ZMod (2 ^ w)), (s j).2)) = funMatrix h.subtract := by
    ext x y
    by_cases same : x.1 = y.1 <;> simp [ctl, funMatrix_apply, Ok.subtract, Prod.ext_iff, same]
  rw [stateFrom, copies, classStages, classStagesBy, subtracting, Staged.mat_map_seq,
    mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
  simp only [↓Staged.mat_seq_clean, Staged.mat_seq, Staged.mat_tidy, Staged.mat_writes, Staged.mat_onSnd,
    Staged.mat_given, subtract]
  rfl

theorem stateFrom_eq_erase (φ : (Fin r → ZMod (2 ^ w)) × A → ℂ) :
    h.stateFrom φ = funMatrix h.erase *ᵥ tensorOfFamily fun _ => φ := by
  rw [stateFrom, mulVec_mulVec, funMatrix_mul]
  rfl

/-- `Θ ⊗ |0⟩` -/
@[expose] noncomputable def ideal (w : ℕ) (a₀ : A) : h.Reg w A → ℂ :=
  tensorOfTwo (classState P.S P.Ω √P.sSq P.sStar P.ψ h.store) (ket fun _ => (0, a₀))

/-- The representation `U` of `Aut V` on the register of the circuit. -/
noncomputable abbrev rep (w : ℕ) (A : Type) [Fintype A] [DecidableEq A] : Representation (V ≃ₗ[ℤ] V) (h.Reg w A) :=
  (permRep (V ≃ₗ[ℤ] V) h.Store).beside _

variable {φ φ' : (Fin r → ZMod (2 ^ w)) × A → ℂ}

private theorem nsq_stateFrom_eq : nsq (h.stateFrom φ) = nsq φ ^ ν := by
  simp [stateFrom_eq_erase, nsq_mulVec_of_isometry _ (funMatrix_isometry h.erase_injective)]

theorem nsq_stateFrom (hφ : nsq φ = 1) : nsq (h.stateFrom φ) = 1 := by rw [nsq_stateFrom_eq, hφ, one_pow]

private theorem stateFrom_smul (c : ℂ) : h.stateFrom (c • φ) = c ^ ν • h.stateFrom φ := by
  rw [stateFrom, tensorOfFamily.map_smul_univ (fun _ => c) fun _ => φ, Fin.prod_const, mulVec_smul, mulVec_smul,
    stateFrom]

private theorem stateFrom_erase (s : Fin ν → (Fin r → ZMod (2 ^ w)) × A) :
    h.stateFrom φ (h.erase s) = ∏ j, φ (s j) :=
  h.stateFrom_eq_erase φ ▸ funMatrix_mulVec_apply h.erase_injective _ s

private theorem stateFrom_nonneg (hφ : 0 ≤ φ) : 0 ≤ h.stateFrom φ :=
  funMatrix_mulVec_nonneg _ (funMatrix_mulVec_nonneg _ fun s => Finset.prod_nonneg fun j _ => hφ (s j))

/-- The errors of the `ν` copies of the sampler add up. -/
private theorem knorm_stateFrom_sub_stateFrom_le (hφ : nsq φ ≤ 1) (hφ' : nsq φ' ≤ 1) :
    knorm (h.stateFrom φ - h.stateFrom φ') ≤ ν * knorm (φ - φ') := by
  rw [stateFrom_eq_erase, stateFrom_eq_erase, ← mulVec_sub,
    knorm_mulVec_of_isometry _ (funMatrix_isometry h.erase_injective)]
  simpa using knorm_tensorOfFamily_sub_le (J := Fin ν) (fun _ => hφ) fun _ => hφ'

end Ok

namespace Good

variable (h : P.Good)
include h

theorem sSq_pos : 0 < P.sSq := h.data.sSq_pos

/-- Proofs of Proposition 3.8 and Theorem 34.3, first paragraph: `F` is injective on `𝒴`. -/
theorem injOn_toStore : P.tuples.InjOn h.toStore := by
  classical
  intro Y hY Y' hY' same
  rw [h.toStore_of_mem hY, h.toStore_of_mem hY'] at same
  exact h.data.injOn_label_split h.distinct hY hY' (congrArg Subtype.val (Option.some.inj same))

variable {A : Type} {a₀ : A}

private theorem read_injective : (h.read (w := w)).Injective := fun _ _ same =>
  funext fun i => ZMod.injective_valMinAbs (congrFun (h.basis.latticePoint_injective (congrArg Subtype.val same)) i)

/-- A vector whose coordinates fit into `w` bits is read back from them. -/
private theorem read_intSolve {y : P.L} (fits : ∀ i, 2 * |intSolve P.e y i| < 2 ^ w) :
    h.read (w := w) (fun i => intSolve P.e y i) = y := by
  rw [Ok.read, funext fun i => ZMod.valMinAbs_intCast (fits i) le_rfl]
  exact Subtype.ext (h.basis.latticePoint_intSolve y.2)

/-- A tuple on which `F'` inverts `F` is erased. -/
private theorem erase_eq {Y : Fin ν → P.L} (hY : Y ∈ P.tuples) (inv : P.recover (P.labelOf Y) = vecs Y)
    {x : Fin ν → Fin r → ZMod (2 ^ w)} (hx : ∀ j, h.read (x j) = Y j) :
    h.erase (fun j => (x j, a₀)) = (h.store (P.labelOf Y), fun _ => (0, a₀)) := by
  have tuple : (fun j => h.vec fun i => (x j i).valMinAbs) = Y := funext hx
  have coords (j) : intSolve P.e (Y j) = fun i => (x j i).valMinAbs := hx j ▸ h.basis.intSolve_latticePoint _
  simp only [Ok.erase, Ok.subtract, Ok.compute, Ok.forward, Ok.backward, tuple, h.toStore_of_mem hY, Ok.ofStore,
    inv, vecs, coords, ZMod.coe_valMinAbs, sub_self]
  exact Prod.ext (h.store_of_mem _).symm rfl

variable [Fintype A] [DecidableEq A]

private theorem nsq_ideal (a₀ : A) : nsq (h.ideal w a₀) = 1 := by
  classical
  have unit := (finsum_eq_sum_of_fintype _).symm.trans (h.data.inner_self h.distinct h.stores_store.injOn)
  rw [Ok.ideal, nsq_tensorOfTwo, nsq_ket, mul_one]
  exact_mod_cast (braket_self _).symm.trans unit

private theorem nsq_gauss_le : nsq (h.gauss w a₀) ≤ 1 := by
  calc nsq (h.gauss w a₀) = ∑ x, (law P.S P.L P.sSq).real (h.read (w := w) x) := by
        rw [Ok.gauss, nsq_mulVec_of_isometry _ (funMatrix_isometry (Prod.mk_left_injective a₀))]
        simp only [nsq, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_sqrt (PMF.real_nonneg ..)]
    _ = (law P.S P.L P.sSq).prob (Finset.univ.image (h.read (w := w))) := by
        rw [PMF.pr_finset, Finset.sum_image h.read_injective.injOn]
    _ ≤ 1 := PMF.pr_le_one ..

/-- The state of the sampler, in the coordinates of the basis `(e_i)`, is as near to `gauss`. -/
private theorem knorm_sub_gauss_le (φ : (Fin r → ZMod (2 ^ w)) × A → ℂ) (c : ℂ) : knorm (φ - c • h.gauss w a₀) ≤
    gap (·, a₀) (fun x i => (x i).valMinAbs) φ (c • squareRootState (formLaw (coordForm P.S P.e P.sSq) 0)) := by
  have amplitudes : (c • squareRootState (formLaw (coordForm P.S P.e P.sSq) 0)) ∘ (fun x i => (x i).valMinAbs) =
      c • fun x : Fin r → ZMod (2 ^ w) => (√((law P.S P.L P.sSq).real (h.read x)) : ℂ) := by
    funext x
    simp only [squareRootState, Function.comp, Pi.smul_apply, ← law_real_equiv h.posDef h.basis h.sSq_pos]
    exact congrArg (fun y => c • (√((law P.S P.L P.sSq).real y) : ℂ)) (Subtype.ext (h.basis.coe_point _))
  refine le_trans (le_of_eq ?_) knorm_le_gap
  rw [amplitudes, mulVec_smul, Ok.gauss]

section
variable (wide : ∀ z : Fin r → ℤ, len P.S (latticePoint P.e z) ≤ P.sStar → ∀ i, 2 * |z i| < 2 ^ w)
  {good : Set (Fin ν → P.L)} (inv : ∀ Y ∈ P.tuples ∩ good, P.recover (P.labelOf Y) = vecs Y)
include wide inv

/-- Proof of Proposition 3.8, Step 3: the register of `Y`, the first of `Ξ` in the paper and the second here, contains
`0` in the terms with `Y ∈ 𝒴 ∩ 𝒴'`. -/
private theorem stateFrom_gauss_apply {Y : Fin ν → P.L} (hY : Y ∈ P.tuples ∩ good) :
    h.stateFrom (h.gauss w a₀) (h.store (P.labelOf Y), fun _ => (0, a₀)) = √(P.samples.real Y) := by
  obtain ⟨⟨spans, short⟩, -⟩ := id hY
  have read_eq (j) : h.read (w := w) (fun i => intSolve P.e (Y j) i) = Y j :=
    h.read_intSolve (wide _ ((h.basis.latticePoint_intSolve (Y j).2).symm ▸ short j))
  rw [← h.erase_eq ⟨spans, short⟩ (inv Y hY) read_eq, Ok.stateFrom_erase, PMF.real_pi,
    sqrt_prod _ fun _ _ => PMF.real_nonneg ..]
  simp [Ok.gauss_apply, read_eq]

/-- Proof of Proposition 3.8, Step 3: `‖Ξ - Θ ⊗ |0⟩‖ ≤ (2δ)^(1/2)`. -/
private theorem knorm_stateFrom_gauss_sub_le {δ : ℝ} (mass : 1 - P.samples.prob (P.tuples ∩ good) ≤ δ) :
    knorm (h.stateFrom (h.gauss w a₀) - h.ideal w a₀) ≤ √(2 * δ) := by
  classical
  have stored : P.tuples.EqOn h.toStore fun Y => h.store (P.labelOf Y) := fun _ hY =>
    (h.toStore_of_mem hY).trans (h.store_of_mem _).symm
  have overlap : P.samples.prob (P.tuples ∩ good) ≤ (braket (h.ideal w a₀) (h.stateFrom (h.gauss w a₀))).re :=
    h.data.pr_le_braket (h.injOn_toStore.congr stored) (h.stateFrom_nonneg (h.gauss_nonneg a₀))
      fun _ => h.stateFrom_gauss_apply wide inv
  have unit : nsq (h.stateFrom (h.gauss w a₀)) ≤ 1 :=
    h.nsq_stateFrom_eq.trans_le (pow_le_one₀ (nsq_nonneg _) h.nsq_gauss_le)
  rw [← knorm_neg, neg_sub, knorm_eq_sqrt, nsq_sub, h.nsq_ideal a₀]
  gcongr
  linarith

end

/-- The error of the preparation. The state `φ` is near the Gaussian state, in registers that represent all
vectors of norm at most `s_*`; `F'` inverts `F` on `𝒴 ∩ 𝒴'`. -/
theorem knorm_stateFrom_sub_le {φ : (Fin r → ZMod (2 ^ w)) × A → ℂ} (hφ : nsq φ = 1) {a₀ : A} {η δ : ℝ} {c : ℂ}
    (hc : ‖c‖ = 1)
    (near : gap (·, a₀) (fun z i => (z i).valMinAbs) φ (c • squareRootState (formLaw (coordForm P.S P.e P.sSq) 0)) ≤ η)
    (wide : ∀ z : Fin r → ℤ, len P.S (latticePoint P.e z) ≤ P.sStar → ∀ i, 2 * |z i| < 2 ^ w)
    {good : Set (Fin ν → P.L)} (inv : ∀ Y ∈ P.tuples ∩ good, P.recover (P.labelOf Y) = vecs Y)
    (mass : 1 - P.samples.prob (P.tuples ∩ good) ≤ δ) :
    knorm (h.stateFrom φ - c ^ ν • h.ideal w a₀) ≤ √(2 * δ) + ν * η := by
  have phase (v : h.Reg w A → ℂ) : knorm (c ^ ν • v) = knorm v := knorm_phase_smul (by rw [norm_pow, hc, one_pow]) v
  have unit : nsq (c • h.gauss w a₀) ≤ 1 := by simpa [nsq_smul, hc] using h.nsq_gauss_le
  calc knorm (h.stateFrom φ - c ^ ν • h.ideal w a₀)
      ≤ knorm (h.stateFrom φ - h.stateFrom (c • h.gauss w a₀)) +
          knorm (h.stateFrom (c • h.gauss w a₀) - c ^ ν • h.ideal w a₀) := knorm_sub_le ..
    _ ≤ ν * knorm (φ - c • h.gauss w a₀) + knorm (h.stateFrom (h.gauss w a₀) - h.ideal w a₀) := by
        rw [h.stateFrom_smul c, ← smul_sub, phase, ← h.stateFrom_smul c]
        exact add_le_add_left (h.knorm_stateFrom_sub_stateFrom_le hφ.le unit) _
    _ ≤ ν * η + √(2 * δ) := by
        gcongr
        · exact (h.knorm_sub_gauss_le φ c).trans near
        · exact h.knorm_stateFrom_gauss_sub_le wide inv mass
    _ = √(2 * δ) + ν * η := add_comm ..

end Good

end Scheme

/-! ## The sizes of the registers of the sampler -/

variable {r β c : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} {RSq : ℚ} (hG : G.PosDef) (red : IsSizeReduced G)
  (short : ∀ i, gsSq G i ≤ RSq) (hR : RSq ≤ 2 ^ β) (det : G.det⁻¹ ≤ 2 ^ c)
include hG

/-- A coordinate is bounded by means of the least eigenvalue, which is at least `det G / (Tr G)^(r-1)`. -/
private theorem coord_sq_le_trace_pow (x : Fin r → ℚ) (i : Fin r) :
    x i ^ 2 ≤ quad G x * G.trace ^ (r - 1) * G.det⁻¹ := by
  have : Nonempty (Fin r) := ⟨i⟩
  have trace_pos := hG.trace_pos
  have coord : x i ^ 2 ≤ x ⬝ᵥ x :=
    sq (x i) ▸ Finset.single_le_sum (f := fun i => x i * x i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have eigen : G.det / G.trace ^ (r - 1) * (x ⬝ᵥ x) ≤ quad G x := by
    have real := quad_mono (posDef_map_ratCast_iff.2 hG).det_div_trace_pow_smul_one_le (castVec (Rat.castHom ℝ) x)
    rw [quad_map, map_smul, Pi.smul_apply, quad_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at real
    simp only [trace, diag_apply, RingHom.mapMatrix_apply, map_apply, dotProduct, castVec_apply, eq_ratCast,
      Fintype.card_fin, smul_eq_mul] at real ⊢
    exact_mod_cast real
  calc x i ^ 2 ≤ x ⬝ᵥ x := coord
    _ = G.det / G.trace ^ (r - 1) * (x ⬝ᵥ x) * G.trace ^ (r - 1) * G.det⁻¹ := by field_simp
    _ ≤ quad G x * G.trace ^ (r - 1) * G.det⁻¹ := by gcongr

include short hR

include red

private theorem trace_le (hr : r ≤ β) : G.trace ≤ 2 ^ (3 * β) := by
  have diag_le := red.diag_le_mul hG fun l => (short l).trans hR
  calc G.trace ≤ r • (r * 2 ^ β : ℚ) := by simpa [trace] using Finset.sum_le_card_nsmul .univ _ _ fun i _ => diag_le i
    _ ≤ 2 ^ β * (2 ^ β * 2 ^ β) := by
        have rank : (r : ℚ) ≤ 2 ^ β := mod_cast hr.trans β.lt_two_pow_self.le
        rw [nsmul_eq_mul]
        gcongr
    _ = 2 ^ (3 * β) := by ring

theorem abs_entry_le (hr : r ≤ β) (i j : Fin r) : |G i j| ≤ 2 ^ (3 * β) :=
  hG.posSemidef.abs_apply_le (fun k => (hG.posSemidef.diag_le_trace k).trans (trace_le hG red short hR hr)) i j

include det

/-- The coordinates of a short vector fit into `w` bits. -/
theorem two_mul_abs_lt (hr : r ≤ β) {a w : ℕ} (hw : 2 + a + 3 * β * β + c < 2 * w) {z : Fin r → ℤ}
    (hz : quad G (ratV z) ≤ 2 ^ a) (i : Fin r) : 2 * |z i| < 2 ^ w := by
  have trace_nonneg := hG.posSemidef.trace_nonneg
  have trace : G.trace ^ (r - 1) ≤ (2 ^ (3 * β)) ^ β :=
    (pow_le_pow_left₀ trace_nonneg (trace_le hG red short hR hr) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega))
  have square : (2 * |(z i : ℚ)|) ^ 2 < (2 ^ w) ^ 2 :=
    calc (2 * |(z i : ℚ)|) ^ 2 = 2 ^ 2 * ratV z i ^ 2 := by rw [mul_pow, sq_abs]; rfl
      _ ≤ 2 ^ 2 * (2 ^ a * (2 ^ (3 * β)) ^ β * 2 ^ c) := by
          gcongr
          exact (coord_sq_le_trace_pow hG (ratV z) i).trans (by gcongr)
      _ = 2 ^ (2 + a + 3 * β * β + c) := by ring
      _ < (2 ^ w) ^ 2 := by rw [← pow_mul, mul_comm w]; exact pow_lt_pow_right₀ one_lt_two hw
  exact_mod_cast lt_of_pow_lt_pow_left₀ 2 (by positivity) square

end QL.Pair
