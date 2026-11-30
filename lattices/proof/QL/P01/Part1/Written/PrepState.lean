/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.SignGroup
import QL.Quantum.Staged.Written.Applied
public import QL.P01.Written.Cleared
public import QL.Quantum.GateSets.Wording
public import QL.P01.Sieve.Group.PrepCircuit
import QL.P01.Part1.Inputs
import QL.Data.Sizes.Rules
import QL.Poly.Tactic.Reuse.Unpack
import QL.P01.LongCircuits.Bridge
public import QL.Close.Long.Basic
import QL.Quantum.Built.Prepare.Regev.Step

/-! # The class state on strings (Definition 3.4, Theorem 3.5); the circuit of Proposition 3.8 is written out -/

public section

namespace QL

open Crypto Ket Sieve Pair Real

namespace Sieve

variable {r β d k : ℕ} {R ε : ℚ} {G W : Matrix (Fin r) (Fin r) ℤ}

open Classical in
/-- The class state on the strings is the class state of Definition 3.4. -/
theorem classVector_eq (hG : Matrix.PosDef G) (κ ν : ℕ) (s sStar : ℝ) : classVector G κ s sStar ν =
    classState hG s sStar fun l : Label G κ ν => some (fun i => (l.cls i).rep, l.gram, l.grams, l.hnf) := by
  simp only [classVector, Pair.classState, classString, label, classRep_coords hG]
  rfl

open Classical in
/-- PAPER. After Definition 3.4: `Tᵀ Gram(B) T` is the Gram matrix of `B T`, the set `𝒴` is finite, and (3.1) holds,
with `Z = ∑ Y ∈ 𝒴, ∏ j, ρ_s(y_j) > 0`. -/
theorem classVector_eq_sum {r ν κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {s sStar : ℝ} (form : Matrix.PosDef G)
    (le : r ≤ ν)
    (s_pos : 0 < s) (sStar_pos : 0 < sStar)
    (span : Submodule.span ℚ {y | y ∈ dualLat G ∧ len (ratM G) y ≤ sStar} = ⊤) :
    let 𝒴 := Pair.tuples (dualLat G) (ratM G) sStar ν
    let ρ (y : dualLat G) := exp (-π * (quad (ratM G) y.1 : ℚ) / s ^ 2)
    let Z := classNorm (dualLat G) (ratM G) s sStar r ν
    (∀ (B : Fin r → dualLat G) (T : Matrix (Fin r) (Fin ν) ℤ),
      (ratM T).transpose * gramOn (ratM G).bilin (vecs B) * ratM T = gramOn (ratM G).bilin (vecs (comb B T))) ∧
    𝒴.Finite ∧ Z = ∑ᶠ Y ∈ 𝒴, ∏ j, ρ (Y j) ∧ 0 < Z ∧ classVector G κ s sStar ν =
      ((√Z : ℝ) : ℂ)⁻¹ • ∑ᶠ Y ∈ 𝒴, ((∏ j, √(ρ (Y j)) : ℝ) : ℂ) • Pi.single (classString G κ (split r Y)) 1 := by
  have data : ClassData (dualLat G) (ratM G) s sStar r ν :=
    ⟨form.map_intCast, isLattice_sharp form.map_intCast, Fintype.card_fin r, le, s_pos, sStar_pos, span⟩
  refine ⟨fun B T => (gram_comb B T).symm, data.finite, data.classNorm_eq_sum, data.finite_support.2, ?_⟩
  rw [classVector_eq form, classState, data.classState_eq_sum]
  simp only [classString, label, classRep_coords form]
  rfl

/-- On the strings that occur it is the state of the finite register, and it vanishes on the others. -/
private theorem classVector_eq_extend (hG : Matrix.PosDef G) {κ ν : ℕ} {s sStar : ℝ}
    (data : ClassData (dualLat G) (ratM G) s sStar r ν) (W : Matrix (Fin r) (Fin r) ℤ) (sSq : ℚ) :
    classVector G κ s sStar ν =
      Function.extend Scheme.Ok.toStr (classState hG s sStar (ok_classScheme hG W sSq sStar ν κ).store) 0 := by
  classical
  rw [classVector_eq hG]
  exact data.classState_along (Scheme.Ok.toStr_injective _) fun l hl =>
    (congrArg Scheme.Ok.toStr ((ok_classScheme hG W sSq sStar ν κ).store_of_mem hl)).symm

/-- PAPER. After Definition 3.4: each class of `ℤ^r / 2^κ G ℤ^r` has exactly one element `(c_i)` with `0 ≤ c_i <
τ_i`. -/
theorem classRep_spec {r κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) (y c : Fin r → ℤ) :
    ((∀ i, 0 ≤ c i ∧ c i < levelForm G κ i i) ∧ ∃ u, ((2 : ℤ) ^ κ • G).mulVec u = c - y) ↔ c = classRep G κ y := by
  have spec : (∀ i, 0 ≤ classRep G κ y i ∧ classRep G κ y i < levelForm G κ i i) ∧
      (Submodule.Quotient.mk (classRep G κ y) : Cls G κ) = Submodule.Quotient.mk y := by
    rw [classRep, ← Cls.rep_mk hG y]
    exact ⟨Cls.rep_mem hG _, Cls.mk_rep hG _⟩
  exact ⟨fun ⟨reduced, same⟩ => (existsUnique_rep hG _).unique ⟨reduced, (Submodule.Quotient.eq _).2 same⟩ spec,
    fun e => e ▸ ⟨spec.1, (Submodule.Quotient.eq _).1 spec.2⟩⟩

/-- The first entry is moved as the classes that it represents. -/
private theorem onStr_rep {ν : ℕ} (hG : Matrix.PosDef G) (x : Gamma G k) (a : Fin r → Cls G (k + 1))
    (t) :
    onStr (ν := ν) G x (some (fun i => (a i).rep, t)) = some (fun i => (toAut G k x (a i)).rep, t) :=
  congrArg some ((ite_eq_left fun _ => classRep_rep hG _).trans
    (Prod.ext (funext fun i => (classRep_mulVec hG x _).trans (by rw [Cls.mk_rep hG])) rfl))

/-- PAPER. After Definition 3.4, with `κ = k + 1`: `Γ` acts on the strings of the register by permutations; a string
whose first entry does not represent an element of `(J^♯ / 2^κ J)^r` is fixed. -/
theorem onStr_acts {r ν k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) :
    onStr (ν := ν) G (1 : Gamma G k) = id ∧ (∀ x y : Gamma G k, onStr (ν := ν) G (x * y) = onStr G x ∘ onStr G y) ∧
    ∀ x : Gamma G k, (onStr (ν := ν) G x).Bijective ∧ ∀ s : Str r ν,
      (¬∀ i j, 0 ≤ s.1 i j ∧ s.1 i j < levelForm G (k + 1) j j) → onStr G x (some s) = some s := by
  have cases (l : Option (Str r ν)) : (∃ (a : Fin r → Cls G (k + 1)) (t : _), l = some (fun i => (a i).rep, t)) ∨
      ∀ x : Gamma G k, onStr G x l = l := by
    obtain _ | s := l
    · exact .inr fun _ => rfl
    refine or_iff_not_imp_left.2 fun other x => congrArg some (ite_eq_right fun reduced => other ?_)
    exact ⟨_, s.2, congrArg some (Prod.ext (funext fun i => (reduced i).symm.trans (Cls.rep_mk hG _).symm) rfl)⟩
  have one : onStr (ν := ν) G (1 : Gamma G k) = id := funext fun l => by
    obtain ⟨a, t, rfl⟩ | fixed := cases l
    exacts [by simp [onStr_rep hG], fixed 1]
  have mul (x y : Gamma G k) : onStr (ν := ν) G (x * y) = onStr G x ∘ onStr G y := funext fun l => by
    obtain ⟨a, t, rfl⟩ | fixed := cases l
    exacts [by simp [onStr_rep hG], by simp only [Function.comp, fixed]]
  refine ⟨one, mul, fun x => ⟨Function.bijective_iff_has_inverse.2 ⟨onStr G x⁻¹, congrFun ?_, congrFun ?_⟩,
    fun s other => ((cases _).resolve_left ?_) x⟩⟩
  · exact (mul ..).symm.trans (inv_mul_cancel x ▸ one)
  · exact (mul ..).symm.trans (mul_inv_cancel x ▸ one)
  · rintro ⟨a, t, ⟨⟩⟩
    exact other fun i => Cls.rep_mem hG (a i)

open Classical in
/-- PAPER. Theorem 3.5, with `κ = k + 1`, in the space whose basis states are all strings; the amplitude of `Δ(x) Θ` at
`l` is that of `Θ` at `x⁻¹ l`. Last clause: the same in a finite register, whose strings `str a` carry `Θ` and are
permuted by `Γ`. -/
theorem class_hides {r ν k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {s sStar : ℝ} (form : Matrix.PosDef G) (hk : 1 ≤ k)
    (le : r ≤ ν) (s_pos : 0 < s) (sStar_pos : 0 < sStar)
    (span : Submodule.span ℚ {y | y ∈ dualLat G ∧ len (ratM G) y ≤ sStar} = ⊤) :
    let Θ := classVector G (k + 1) s sStar ν
    (Pair.pairs (dualLat G) r ν).InjOn (classString G (k + 1)) ∧
    (Function.support Θ).Finite ∧ ∑ᶠ l, star (Θ l) * Θ l = 1 ∧
    (∀ x : Gamma G k, ∑ᶠ l, star (Θ l) * Θ (onStr G x⁻¹ l) = if x ∈ Gamma.signs G k then 1 else 0) ∧
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (str : Λ ↪ Option (Str r ν))
      (Δ : Representation (Gamma G k) Λ), (∀ x a b, Δ.act x b a = if str b = onStr G x (str a) then 1 else 0) ∧
      (∀ l ∉ Set.range str, Θ l = 0) ∧ Hides Δ (.closure (Gamma.signs G k)) (Θ ∘ str) := by
  intro Θ
  have data : ClassData (dualLat G) (ratM G) s sStar r ν :=
    ⟨form.map_intCast, isLattice_sharp form.map_intCast, Fintype.card_fin r, le, s_pos, sStar_pos, span⟩
  let register := ok_classScheme form 0 0 sStar ν (k + 1)
  obtain ⟨one, mul, -⟩ := onStr_acts (ν := ν) (k := k) form
  let : MulAction (Gamma G k) (Option (Str r ν)) :=
    { smul := onStr G, one_smul := congrFun one, mul_smul x y := congrFun (mul x y) }
  have stores : Stores (toAut G k) (occurring G sStar ν (k + 1)) fun l : Label G (k + 1) ν =>
      (some (fun i => (l.cls i).rep, l.gram, l.grams, l.hnf) : Option (Str r ν)) :=
    ⟨fun _ _ _ _ same => register.string_injective (Option.some.inj same), fun x _ _ => (onStr_rep form x ..).symm⟩
  have hides (x : Gamma G k) : ∑ᶠ l, star (Θ l) * Θ (onStr G x⁻¹ l) = if x ∈ Gamma.signs G k then 1 else 0 := by
    simpa only [Θ, classVector_eq form] using! inner_shift_classState form data hk stores x
  have distinct := data.injOn_label_nil (kernel_level_le form (show 2 ≤ k + 1 by omega))
  have inj := register.toStr_injective
  have state : Θ = _ := classVector_eq_extend form data 0 0
  have off (l) (hl : l ∉ Set.range (Scheme.Ok.toStr (h := register))) : Θ l = 0 :=
    (congrFun state l).trans (Function.extend_apply' _ _ _ hl)
  let := MulAction.compHom register.Store (toAut G k)
  refine ⟨fun p hp q hq same => distinct hp hq (register.string_injective ?_),
    (Set.finite_range _).subset fun l ne => by_contra fun hl => ne (off l hl), ?_, hides, register.Store,
    inferInstance, inferInstance, ⟨_, inj⟩, permRep _ _, fun x a b => ?_, off, ?_⟩
  · simpa only [classString, label, classRep_coords form, Option.some.injEq, Scheme.string] using! same
  · simpa only [inv_one, one, id, show (1 : Gamma G k) ∈ Gamma.signs G k from (Gamma.hidden k form).one_mem, ite_true]
      using hides 1
  · simp only [permRep, funMatrix_apply, Function.Embedding.coeFn_mk, onStr_toStr form, inj.eq_iff]
    rfl
  · rw [closure_signs form, state]
    exact (Function.extend_comp inj ..).symm ▸ hides_classState form data hk
      (⟨register.stores_store.injOn, fun x => register.stores_store.smul (toAut G k x)⟩ : Stores _ _ register.store)

open Classical in
/-- PAPER. Proof of Proposition 3.8, first paragraph, and Remark 3.7, last sentence: the squared amplitudes of `Θ` are
the conditional probabilities `𝒟(Y) / 𝒟(𝒴)`. So `Θ` is the superposition of the strings
`(B_Y mod 2^κ J, Gram(B_Y), T_Y)` for `ν` Gaussian samples `Y` that span `J_ℚ` and have norm at most `s_*`; `κ = k +
1`. -/
theorem norm_sq_classVector {r ν k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {sSq : ℚ} {sStar : ℝ} (form : Matrix.PosDef G)
    (hk : 1 ≤ k) (le : r ≤ ν) (s_pos : 0 < sSq) (sStar_pos : 0 < sStar)
    (span : Submodule.span ℚ {y | y ∈ dualLat G ∧ len (ratM G) y ≤ sStar} = ⊤) :
    let 𝒴 := Pair.tuples (dualLat G) (ratM G) sStar ν
    let 𝒟 := PMF.pi fun _ : Fin ν => law (ratM G) (dualLat G) sSq
    ∀ Y ∈ 𝒴, ‖classVector G (k + 1) √sSq sStar ν (classString G (k + 1) (split r Y))‖ ^ 2 = 𝒟.real Y / 𝒟.prob 𝒴 := by
  intro 𝒴 𝒟 Y mem
  have width : 0 < √(sSq : ℝ) := sqrt_pos.2 (mod_cast s_pos)
  have data : ClassData (dualLat G) (ratM G) √sSq sStar r ν :=
    ⟨form.map_intCast, isLattice_sharp form.map_intCast, Fintype.card_fin r, le, width, sStar_pos, span⟩
  have lattice := data.lat
  have string (p) : classString (ν := ν) G (k + 1) p = (fun l : Label G (k + 1) ν =>
      some (fun i => (l.cls i).rep, l.gram, l.grams, l.hnf)) (label (ratM G) [] (level form (k + 1)) p) := by
    simp only [classString, label, classRep_coords form]
    rfl
  have distinct := (class_hides form hk le width sStar_pos span).1.comp
    ((injOn_split data.card).mono fun _ => And.left) fun Y (hY : Y ∈ 𝒴) => (split_spec data.card hY.1).1
  rw [classVector_eq form, string, PMF.real_pi]
  exact data.norm_sq_classState
    (fun Y hY Y' hY' same => distinct hY hY' ((string _).trans (same.trans (string _).symm))) mem

namespace PrepInput

variable (h : PrepInput β R d ε G W)
include h

private theorem classVector_eq_extend (κ : ℕ) : classVector G κ √(d * R) √(d * R * (r + 2 * d) / 3) (4 * r * d) =
    Function.extend Scheme.Ok.toStr
      (classState h.form √(d * R : ℚ) (radius r d (d * R)) (ok_scheme h.form W R d κ).store) 0 := by
  rw [← Rat.cast_natCast d, ← Rat.cast_mul]
  exact Sieve.classVector_eq_extend h.form h.classData ..

/-- `Θ ⊗ |0⟩` on the contents of the register. -/
theorem ideal_eq (κ w : ℕ) {A : Type} [Zero A] [DecidableEq A] :
    besideZero (classVector G κ √(d * R) √(d * R * (r + 2 * d) / 3) (4 * r * d)) ∘ Prod.map Scheme.Ok.toStr id =
      prepIdeal h.form W R d κ w (0 : A) := by
  funext t
  simp only [Function.comp, besideZero, h.classVector_eq_extend, Prod.map, prepIdeal,
    (Scheme.Ok.toStr_injective (ok_scheme h.form W R d κ)).extend_apply, Scheme.Ok.ideal, tensorOfTwo_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  congr

/-- It vanishes on all other strings. -/
theorem ideal_eq_zero (κ : ℕ) {N : Type} [Zero N] (t : Option (Str r (4 * r * d)) × N)
    (off : t ∉ Set.range (Prod.map (ok_scheme h.form W R d κ).toStr id)) :
    besideZero (classVector G κ √(d * R) √(d * R * (r + 2 * d) / 3) (4 * r * d)) t = 0 := by
  rw [besideZero, h.classVector_eq_extend, Function.extend_apply', Pi.zero_apply, ite_self]
  exact fun ⟨l, same⟩ => off ⟨(l, t.2), Prod.ext same rfl⟩

private theorem near (hκ : 2 * d * R ≤ 2 ^ (k + 1)) :
    StateNear id ((prepCircuit β R d (k + 1) ε G W).mat · ())
      (besideZero (classVector G (k + 1) √(d * R) √(d * R * (r + 2 * d) / 3) (4 * r * d)))
      (√(3 * (4 * r * d + r + r * (4 * r * d)) * exp (-d)) + ε) := by
  have part := (h.along_prep (k := k)).mat
  have circuit : (fun t => (prepCircuit β R d (k + 1) ε G W).mat t ()) ∘ Prod.map Scheme.Ok.toStr id =
      prepState h.form W R d (k + 1) (column β R d ε G W) :=
    (funext fun t => part.eq t ()).trans h.mat_circuit
  have ideal := h.ideal_eq (k + 1) (columnWidth r β d ε) (A := ColumnAnc r β d ε)
  exact .of_knorm (circuit ▸ ideal ▸ h.knorm_sub_le hκ) part.tgt (part.out · ()) (h.ideal_eq_zero _)

end PrepInput

end Sieve

/-- The parameters of Proposition 3.8, with `κ = k + 1`. -/
private structure IntLat.PrepTold : Type where
  (r β d k : ℕ)
  (R ε : ℚ)
  le : r ≤ β
  bits : leafCount (R, ε) ≤ β
  input : ∀ x : UnitsData r β R, PrepInput β R d ε x.G x.W

/-- The register of Proposition 3.8, written anew; the third entry of a string, the list of further Gram matrices, is
left out where it is empty. -/
abbrev IntLat.ClearedReg (r β d : ℕ) (ε : ℚ) : Type :=
  Cleared (Str r (4 * r * d)) (Samples (4 * r * d) r (columnWidth r β d ε) (ColumnAnc r β d ε))
    (fun t => t.hd ⫶ t.tl.hd ⫶ t.tl.tl.tl) fun t => t.hd ⫶ t.tl.hd ⫶ .nil ⫶ t.tl.tl

noncomputable instance {r β d ε} : Enc (IntLat.ClearedReg r β d ε) :=
  @Cleared.written _ _ _ _ inferInstance inferInstance inferInstance

/-- The circuit of Proposition 3.8, followed by a step after which a basis state of the class state stands alone in the
output register. -/
@[expose] def IntLat.ClearedPrep (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (r β : ℕ) (R : ℚ) (d κ : ℕ) (ε : ℚ), 1 ≤ r → 2 ≤ R → 0 < ε → ε ≤ 1 / 2 → leafCount (R, ε) ≤ β →
    9 + 4 * log r ≤ d → 2 * d * R ≤ 2 ^ κ →
    Common.Builds (B := fun _ => ClearedReg r β d ε) 𝒢 P
      (UnaryNumber.mk r, UnaryNumber.mk β, R, UnaryNumber.mk d, UnaryNumber.mk κ, ε) ((β + d + κ + 2) ^ C)
      fun x : UnitsData r β R => (prepCircuit β R d κ ε x.G x.W).seq (.map id)

private theorem IntLat.exists_writers {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    (∃ᵈ (s : Tape.Source) (C : ℕ), PrepCircuit 𝒢 s.det C) ∧ ∃ (s : Tape.Source) (C : ℕ), ClearedPrep 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let told (i : PrepTold) :=
    (UnaryNumber.mk i.r, UnaryNumber.mk i.β, i.R, UnaryNumber.mk i.d, UnaryNumber.mk (i.k + 1), i.ε)
  let size (i : PrepTold) := i.β + i.d + (i.k + 1)
  let X (i : PrepTold) := UnitsData i.r i.β i.R
  have short {Γ : PrepTold → BinaryTree} : PBd ⟨PrepTold, Γ, size⟩ fun i => leafCount (told i) := by
    refine (((PBd.const 3).mul .sz).add (.const 4)).of_le fun i => ?_
    change leafCount (told i) ≤ 3 * size i + 4
    have rank := i.le
    have bits := i.bits
    simp [leafCount, told, size] at bits ⊢
    omega
  let Γ := Tape.shown told size
  have all : Poly Γ told := ⟨.inp, short⟩
  unpack all with hr hβ hR hd hκ hε
  have hk : PolyU Γ PrepTold.k := hκ.un_pred
  have fine : ((QCtx.of Γ).reg X).Fine :=
    (QCtx.Fine.of ((hβ.un_add hd).un_add hκ) short).ext (.of_le hβ.bd fun _ x _ => x.bits)
  have input : Poly ((QCtx.of Γ).reg X).all fun j => j.2.1 := .var
  unpack input with hG hW
  have circuit := QStg.prep fine.ok hr hβ hd hR hε hG hW (fun j => j.1.input j.2.1) hk
  have onStrings := circuit.along (fun j => (j.1.input j.2.1).along_prep) (fun _ _ => rfl)
    fun _ t => congrArg (· ⫶ _) (Scheme.Ok.enc_toStr _ t.1)
  have staged := onStrings.iff (P₁ := ⊤) (by simp) fun _ _ => .rfl
  have valid {r β R d ε} hr hR pos le (bits : leafCount (R, ε) ≤ β) hd (x : UnitsData r β R) :
      PrepInput β R d ε x.G x.W :=
    ⟨hr, hR, pos, le, x.form, x.short, (Nat.le_add_right ..).trans bits, (Nat.le_add_right ..).trans x.bits, hd⟩
  have level {r d : ℕ} {R : ℚ} (hR : 2 ≤ R) (hd : 9 + 4 * log r ≤ d) : ¬2 * d * R ≤ 2 ^ 0 := by
    have nine : (9 : ℚ) ≤ d := mod_cast nine_le hd
    nlinarith
  constructor
  · obtain ⟨s, C, builds⟩ := QStg.exists_builds words short
      (U := fun i (x : X i) => prepCircuit i.β i.R i.d (i.k + 1) i.ε x.G x.W) fine staged
    refine ⟨s, C, fun r β R d κ ε hr hR pos le bits hd hκ => ?_⟩
    replace valid := valid hr hR pos le bits hd
    obtain _ | k := κ
    · exact absurd hκ (level hR hd)
    refine ⟨fun ⟨x⟩ => ?_, fun x => (valid x).near hκ⟩
    simpa [size] using builds ⟨r, β, d, k, R, ε, (valid x).r_le, bits, valid⟩ ⟨x⟩
  have number : PolyU Γ fun i => 4 * i.r * i.d := ((Poly.const (UnaryNumber.mk 4)).un_mul hr).un_mul hd
  have zero := Poly.pi_zero (.fin number) (Poly.columnZero (Q := .of Γ) hr hβ hd hε)
  obtain ⟨s, C, builds⟩ := QStg.exists_builds words short (B := fun i _ => ClearedReg i.r i.β i.d i.ε)
    (U := fun i (x : X i) => (prepCircuit i.β i.R i.d (i.k + 1) i.ε x.G x.W).seq (.map id)) fine
    (.cleared fine.ok staged (fine.ok.poly zero) (fun j => Cleared.hd_ne_nil (j.1.input j.2.1).one_le)
      (fun _ => by poly) fun _ => by poly)
  refine ⟨s, C, fun r β R d κ ε hr hR pos le bits hd hκ ⟨x⟩ => ?_⟩
  replace valid := valid hr hR pos le bits hd
  obtain _ | k := κ
  · exact absurd hκ (level hR hd)
  simpa [size] using builds ⟨r, β, d, k, R, ε, (valid x).r_le, bits, valid⟩ ⟨x⟩

/-- Proposition 3.8, the circuit is written out. -/
theorem IntLat.prep_circuit {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), PrepCircuit 𝒢 s.det C := (exists_writers words).1

theorem IntLat.cleared_prep {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ (s : Tape.Source) (C : ℕ), ClearedPrep 𝒢 s.det C := (exists_writers words).2

end QL
