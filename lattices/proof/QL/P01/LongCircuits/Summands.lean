/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.PrepCircuit
public import QL.P01.Sieve.Group.Sorted
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Long.LAlong
import QL.P01.LongCircuits.SieveStages
import QL.P01.Pair.Poly
import QL.P01.Sieve.Group.Params
public import QL.P01.Sieve.Stages
public import QL.Quantum.Staged.Long.CStg
import QL.Quantum.Staged.Long.Nested

/-! # The unimodular summands (Theorem 5.2) -/

public section

namespace QL

open Sieve F2 Pair Gamma
open IntLat (IsSorted sortBits perm_sortBits isSorted_sortBits)

/-- The basis is found by Gaussian elimination. -/
instance elimination : Elimination :=
  ⟨fun o => Echelon.orthList _ (List.ofFn o), fun _ _ => isOrthBasis_orthList⟩

theorem Trial.Along.ctrial [Extra] {Q : QCtx} {N W : Q.par.ι → ℕ} {Y : Q.all.ι → Type} [∀ j, Enc (Y j)]
    {R₀ R : ∀ j, Trial (Y j)} (along : ∀ j, (R₀ j).Along (R j)) (h : CTrial Q N W R₀) : CTrial Q N W R :=
  h.along (fun j => (along j).choose_spec.1) (fun j => (along j).choose_spec.2.1) fun j => (along j).choose_spec.2.2

namespace Sieve

open F2

variable {r : ℕ}

/-- The parameters `r`, `β`, `R` and the input of Theorem 5.2. -/
structure UnitsInput (β : ℕ) (R : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) : Prop where
  one_le : 1 ≤ r
  le : r ≤ β
  two_le : 2 ≤ R
  leafCount_R : leafCount R ≤ β
  leafCount_input : leafCount (G, W) ≤ β
  form : Matrix.PosDef G
  short : IsShortDual G W R

noncomputable instance {β d : ℕ} {ε : ℚ} : DecidableEq (ColumnAnc r β d ε) := inferInstance

/-- The distribution of the output of Algorithm 4.10 with the parameters of Table 5.1, where `Prep` is the circuit of
Proposition 3.8 for `ε = 1 / (16 N)`. -/
@[expose] noncomputable def listsLaw (β : ℕ) (R : ℚ) {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G)
    (W : Matrix (Fin r) (Fin r) ℤ) : PMF (Fin r → Gamma G (parKappa r R - 1)) :=
  liftLaw (prepRep hG W R (parD r R) (parKappa r R - 1) _ _).act
    (prepState hG W R (parD r R) (parKappa r R - 1 + 1)
      (column (classBits r β R) R (parD r R) (1 / (16 * parN r R)) G W))
    Elimination.basis (parKappa r R - 1 - 1)

open Classical in
/-- The distribution of the output of the circuit: Algorithm 4.10, Steps 1 and 2, and the list is sorted. -/
@[expose] noncomputable def units (β : ℕ) (R : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) :
    PMF (List (Submodule ℤ (Fin r → ℤ))) :=
  if hG : Matrix.PosDef G then ((listsLaw β R hG W).map (readOut W)).map sortBits else .pure []

variable {β : ℕ} {R : ℚ} {G W : Matrix (Fin r) (Fin r) ℤ}

/-- Proposition 3.8 applies: `classBits` bounds the total bit length of the input, `R` and `ε`. -/
theorem UnitsInput.prepInput (h : UnitsInput β R G W) :
    PrepInput (classBits r β R) R (parD r R) (1 / (16 * parN r R)) G W :=
  have hN : (1 : ℚ) ≤ parN r R := by exact_mod_cast parN_pos (R := R) h.one_le
  have total : leafCount G + leafCount W + leafCount R + leafCount (1 / (16 * parN r R) : ℚ) ≤ classBits r β R :=
    Nat.add_le_add_right ((Nat.add_le_add h.leafCount_input h.leafCount_R).trans_eq (two_mul β).symm) _
  ⟨h.one_le, h.two_le, by positivity, one_div_le_one_div_of_le two_pos (by linarith), h.form, h.short, by omega,
    by omega, (par_read h.one_le h.two_le).1⟩

/-! ## The output -/

section
variable (h : UnitsInput β R G W)
include h

private theorem units_eq : units β R G W = ((listsLaw β R h.form W).map (readOut W)).map sortBits :=
  dite_eq_left h.form

/-- `ε₁ ≤ 1 / (8 N)`, so the output of Algorithm 4.10 generates `H` with probability at least `1 - 1/16 - 1/8`. -/
private theorem pr_listsLaw :
    1 - 1 / 16 - 1 / 8 ≤ (listsLaw β R h.form W).prob {L | Subgroup.closure (Set.range L) = hidden _ h.form} := by
  have two_le : 2 ≤ parKappa r R := two_le_parKappa h.one_le h.two_le
  have level : parKappa r R - 1 + 1 = parKappa r R := by omega
  have reading := parKappa_le_iff.1 level.ge
  have hides := hides_prepIdeal h.form h.one_le h.two_le h.short (par_read h.one_le h.two_le).1 reading
    (0 : ColumnAnc r (classBits r β R) (parD r R) (1 / (16 * parN r R)))
    (w := columnWidth r (classBits r β R) (parD r R) (1 / (16 * parN r R)))
  have generates := thm_sieve.generates (by omega) isOrthBasis_orthList hides h.prepInput.nsq_prepState
    (h.prepInput.knorm_sub_le reading)
  refine le_trans ?_ generates
  rw [level, ← parN]
  exact sub_le_sub_left (parN_mul_error_le h.one_le h.two_le) _

end

/-! ## The law of the circuit -/

private theorem retained_eq {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (W) (L : Fin r → Gamma G k) :
    ((List.range r).map fun l => retained W ((List.ofFn L).getD l 1)).reduceOption =
      (List.ofFn L).filterMap (retained W) := by
  have members : (List.range r).map ((List.ofFn L).getD · 1) = List.ofFn L :=
    List.ext_getElem (by simp) fun l _ hl => by simp [show l < r by simpa using hl]
  rw [List.reduceOption, ← Function.comp_def (retained W), ← List.map_map, members, List.filterMap_map,
    Function.id_comp]

private theorem take_retained {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (W) (L : Fin r → Gamma G k) :
    ((List.ofFn L).filterMap (retained W)).take r = (List.ofFn L).filterMap (retained W) :=
  List.take_of_length_le ((List.length_filterMap_le ..).trans_eq List.length_ofFn)

private theorem hasLaw_readTrial {r k : ℕ} (G W : Matrix (Fin r) (Fin r) ℤ) (L : Fin r → Gamma G k) :
    (readTrial G W L).HasLaw (.pure (sortBits (readOut W L))) := by
  have member (x : Gamma G k) : (projecting G W ((ratM W)⁻¹, (ratM G)⁻¹) x).Yields (retained W x) := by
    unfold projecting
    exact .given (.given (.value _))
  have members : (Staged.appending (fun l _ =>
      projecting G W ((ratM W)⁻¹, (ratM G)⁻¹) ((List.ofFn L).getD l 1)) r).Yields _ :=
    .appending (v := fun l => retained W ((List.ofFn L).getD l 1)) (fun _ => member _) r
  refine (Staged.Yields.given (members.givenBy (.given (.fold _ splitBy [] r
    (C := fun lists => .given (lists.map image) fun l => .writes (fun _ => sortBits l) id) (.given ?_))))).hasLaw
  rw [retained_eq, take_retained]
  exact .value _

variable (h : UnitsInput β R G W)

/-- Algorithm 4.10 on the strings that occur. -/
private noncomputable def UnitsInput.lists : Trial (Fin r → Gamma G (parKappa r R - 1)) :=
  lifting (finiteAction h.form W R (parD r R) _ _ _) (h.prepInput.circuit _) Elimination.basis

private theorem UnitsInput.along : h.lists.Along (lifting (classAction G _ _)
    (prepCircuit (classBits r β R) R (parD r R) (parKappa r R - 1 + 1) (1 / (16 * parN r R)) G W)
    Elimination.basis) :=
  along_lifting (along_action h.form) h.prepInput.along_prep
    (fun x => congrArg (· ⫶ enc x.2) (Scheme.Ok.enc_toStr _ x.1)) _

private theorem copies_le (r : ℕ) (R : ℚ) : copies r (parKappa r R - 1 + 1) ≤ parN r R + 2 * (r + 4) := by
  rw [parN]
  rcases parKappa r R with _ | κ
  · have := (Nat.clog_le_iff_le_pow one_lt_two (x := 16 * (r + 1)) (y := r + 4)).2
      (by have := r.lt_two_pow_self; rw [pow_add]; omega)
    simp only [copies, outcomes]; grind
  · simp

end Sieve

/-! ## The size -/

section
variable [Extra] {Q : QCtx} (hQ : Q.Ok) {r k : Q.par.ι → ℕ} (hr : PolyU Q.par r)
  {G W : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ} (hG : Poly Q.all G) (form : ∀ j, Matrix.PosDef (G j))
include hQ hG form

omit form in
/-- Step 1 of Theorem 5.2 for one `x`, the inverses of `W` and `G` being held. -/
private theorem QStg.projecting (hk : PolyU Q.par k) (hW : Poly Q.all W)
    (inverses : Poly Q.all fun j => ((ratM (W j))⁻¹, (ratM (G j))⁻¹)) {x : ∀ j, Gamma (G j) (k (Q.π j))}
    (hx : Poly Q.all x) :
    QStg Q True ⊤ (fun j o => o = retained (W j) (x j)) fun j =>
      projecting (G j) (W j) ((ratM (W j))⁻¹, (ratM (G j))⁻¹) (x j) := by
  have hk' : PolyU Q.all _ := hQ.poly hk
  have numbers := Poly.pairings hG hk' hW hx
  refine .given_share hQ numbers fun held => ?_
  have ok := hQ.ext numbers.small
  have map := Poly.mapWith hG.weaken hk'.bd.weaken inverses.fst.weaken held
  exact .given_share ok map fun held => .value (ok.ext map.small)
    (.sieve_retain hG.weaken⁺ inverses.snd.weaken⁺ held)

include hr

/-- Step 2 of Theorem 5.2. -/
private theorem QStg.splitting {q : ∀ j, List (Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ)} (hq : Poly Q.all q)
    (mem : ∀ j, ∀ p ∈ q j, p ∈ Sieve.BB (G j)) (few : ∀ j, (q j).take (r (Q.π j)) = q j) :
    QStg Q False ⊤ (fun j l => l = sortBits (((q j).foldl splitBy []).map Sieve.image)) fun j =>
      Staged.givenBy (A := Unit) (.appending (Sieve.splitting (q j)) (r (Q.π j))) fun lists =>
        .given ((lists.getLastD []).map Sieve.image) fun l => .writes (fun _ => sortBits l) id := by
  have hr' : PolyU Q.all _ := hQ.poly hr
  have ⟨round, states⟩ := splitBy_rounds (.const 1) (.fin hr') (fun j => (signs_boolean (form j)).toIdems) mem
    (Poly.small_BB hG form hr') (hr'.bd.of_le fun _ => (Fintype.card_fin _).le)
    fun j => (signs_boolean (form j)).ncard_atoms_le
  refine .fold hr hq .nil round states hQ (C := fun _ atoms => .given (atoms.map Sieve.image) fun l =>
    .writes (fun _ => sortBits l) id) fun small atoms => ?_
  have ok := hQ.ext small
  simp only [few] at atoms ⊢
  have lattices := Poly.images hG.weaken (fun _ => form _) hr'.weaken (fun _ => mem _) atoms
  exact .given_share ok lattices fun held => .value (ok.ext lattices.small) (.sortBits hr'.weaken⁺ held)

variable (hk : PolyU Q.par k) (hW : Poly Q.all W) {L : ∀ j, Fin (r (Q.π j)) → Gamma (G j) (k (Q.π j))}
  (hL : Poly Q.all L)
include hk hW hL

/-- Steps 1 and 2 of Theorem 5.2, the inverses of `W` and `G` being held. -/
private theorem QStg.reading (inverses : Poly Q.all fun j => ((ratM (W j))⁻¹, (ratM (G j))⁻¹)) :
    QStg Q False ⊤ (fun j l => l = sortBits (readOut (W j) (L j))) fun j => Staged.givenBy (A := Unit)
      (.appending (fun l _ => Sieve.projecting (G j) (W j) ((ratM (W j))⁻¹, (ratM (G j))⁻¹)
        ((List.ofFn (L j)).getD l 1)) (r (Q.π j))) fun p =>
        .given p.reduceOption fun q => .givenBy (.appending (Sieve.splitting q) (r (Q.π j))) fun lists =>
          .given ((lists.getLastD []).map Sieve.image) fun l => .writes (fun _ => sortBits l) id := by
  have index : PolyU (Q.round r).all fun p => p.2.1.n := Poly.var.un_n
  have group : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.pbd hr.bd) (hQ.pbd hk.bd)
  have entry : Poly (Q.round r).all fun p => (List.ofFn (L p.1)).getD p.2.1.n 1 :=
    have read : Poly (Q.round r).all fun p => L p.1 ⟨p.2.1.n, p.2.2⟩ := hL.weaken.app index.toPoly.fin_mk
    (read.resize_small group.weaken fun _ => trivial).congr fun p => by simp [show p.2.1.n < _ from p.2.2]
  have member := QStg.projecting (r := fun p => r p.1) (G := fun p => G p.1) (W := fun p => W p.1) (hQ.round r)
    hG.weaken hk.weaken hW.weaken inverses.weaken entry
  have rounds : Small Q.all (fun _ => UnaryNumber) fun j l => l.n < r (Q.π j) :=
    .of_le (hQ.pbd hr.bd) fun _ l hl => (BinaryTree.size_ofUnary l.n).trans_le hl
  have members := QStg.appending (v := fun j l => retained (W j) ((List.ofFn (L j)).getD l 1))
    (D := fun j l _ => Sieve.projecting (G j) (W j) ((ratM (W j))⁻¹, (ratM (G j))⁻¹) ((List.ofFn (L j)).getD l 1))
    hQ hr
    ((rounds.bind member.tgt.small).mono fun _ _ ⟨l, hl, e⟩ => ⟨⟨l⟩, hl, e⟩) member.weaken
  refine .givenBy members fun maps => ?_
  have ok := hQ.ext members.tgt.small
  have kept := maps.list_filterMap (f := fun _ => id) .var
  refine .given_share ok kept fun held => ?_
  simp only [retained_eq] at held ⊢
  exact .splitting (ok.ext kept.small) hr hG.weaken⁺ (fun _ => form _) held (fun _ => mem_BB_of_mem_retained (form _))
    fun _ => take_retained ..

omit hQ in
/-- Steps 1 and 2 of Theorem 5.2. -/
private theorem CTrial.readTrial (hQ : Q.Fine) {N V : Q.par.ι → ℕ} (hV : Poly Q.par V) :
    CTrial Q N V fun j => readTrial (G j) (W j) (L j) :=
  have inverses := hW.matrix_intCast.matrix_inv.mk hG.matrix_intCast.matrix_inv
  .register (P := fun j l => l = sortBits (readOut (W j) (L j))) hQ hV (.given_share hQ.ok inverses fun held =>
    .reading (hQ.ok.ext inverses.small) hr hG.weaken (fun _ => form _) hk hW.weaken hL.weaken held)

end

namespace CTrial

variable [Extra] [Extra.Had]
  {Q : QCtx} (hQ : Q.Fine) {r β : Q.par.ι → ℕ} {R : Q.par.ι → ℚ} (hr : PolyU Q.par r) (hβ : PolyU Q.par β)
  (hR : Poly Q.par R) {G W : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ} (hG : Poly Q.all G) (hW : Poly Q.all W)
  (h : ∀ j, UnitsInput (β (Q.π j)) (R (Q.π j)) (G j) (W j))
include hQ hr hβ hR hG hW h

/-- Algorithm 4.10 has size at most `N poly(Q)`, and `Q = poly(β)`, as `κ`, `d` and `lg N` are `poly(β)`. -/
private theorem lists : CTrial Q (fun i => copies (r i) (parKappa (r i) (R i) - 1 + 1))
    (fun i => copies (r i) (parKappa (r i) (R i) - 1 + 1)) fun j => (h j).lists := by
  have hk : PolyU Q.par fun i => parKappa (r i) (R i) - 1 := (Poly.un_parKappa hr hR).un_sub (.const _)
  have hd := Poly.un_parD hr hR
  have hN := Poly.parN hr hR
  have hε := (Poly.const 1).rat_div ((Poly.const 16).rat_mul hN.rat_natCast)
  have bits : PolyU Q.par fun i => classBits (r i) (β i) (R i) :=
    ((Poly.const (UnaryNumber.mk 2)).un_mul hβ).un_add hε.un_leafCount
  have prep := QStg.prep hQ.ok hr bits hd hR hε hG hW (fun j => (h j).prepInput) hk
  have ⟨_, hb, le⟩ := prep.tgt.small
  have act := QStg.prepAction hr hk hd hR hG hW (fun j => (h j).short) hQ.ok (rev := False)
    (w := fun i => columnWidth (r i) (classBits (r i) (β i) (R i)) (parD (r i) (R i)) (1 / (16 * parN (r i) (R i))))
    (A := fun j => ColumnAnc (r (Q.π j)) (classBits (r (Q.π j)) (β (Q.π j)) (R (Q.π j)))
      (parD (r (Q.π j)) (R (Q.π j))) _)
    (form := fun j => (h j).form) (.of_le hb fun j s _ => (Nat.le_add_left ..).trans (le j (none, s) trivial))
  exact thm_sieve.size hQ hr hk (T := fun j => finiteAction (h j).form (W j) (R (Q.π j)) _ _ _ _) act (.small hQ prep)
    (.formMod (hQ.ok.poly hk) hG)

/-- Algorithm 4.10, then Steps 1 and 2 on its output. -/
private theorem units : CTrial Q (fun i => parN (r i) (R i)) (fun i => parN (r i) (R i))
    fun j => unitsTrial (β (Q.π j)) (R (Q.π j)) (G j) (W j) := by
  have hk : PolyU Q.par fun i => parKappa (r i) (R i) - 1 := (Poly.un_parKappa hr hR).un_sub (.const _)
  have hN := Poly.parN hr hR
  have factor := (PBd.const 2).mul (hr.bd.add (.const 4)) |>.add (.const 1)
  have le i : copies (r i) (parKappa (r i) (R i) - 1 + 1) ≤ (2 * (r i + 4) + 1) * (parN (r i) (R i) + 1) :=
    (copies_le ..).trans (by nlinarith [Nat.zero_le (r i * parN (r i) (R i))])
  have onStrings := Trial.Along.ctrial (fun j => (h j).along) (lists hQ hr hβ hR hG hW h)
  have lifted := (onStrings.absorb factor le).absorbSpace hN factor le
  have output : Q.Reg fun j => Fin (r (Q.π j)) → Gamma (G j) (parKappa (r (Q.π j)) (R (Q.π j)) - 1) :=
    (Small.finPi (hQ.ok.pbd hr.bd) (.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd))).mono fun _ _ _ _ => trivial
  obtain ⟨short, out, γ, hγ, tidy, run⟩ := lifted.bind (L := fun j => Sieve.readTrial (G j) (W j))
    (.readTrial (Q := Q.ext _ _) hr hG.weaken (fun p => (h p.1).form) hk hW.weaken .var
      (hQ.ext (output.mono fun _ _ _ => trivial)) hN)
  exact ⟨short, out, γ, hγ, tidy, run.imp fun _ circuit => LStgX.named circuit 1⟩

end CTrial

/-- The assertions of Theorem 5.2 on the circuit `unitsTrial`. -/
structure Sieve.UnitsSpec [Extra] : Prop where
  /-- It is uniform, of size at most `N(r, R) poly(β)`. -/
  size : ∀ {Q : QCtx}, Q.Fine → ∀ {r β : Q.par.ι → ℕ} {R : Q.par.ι → ℚ}, PolyU Q.par r → PolyU Q.par β → Poly Q.par R →
    ∀ {G W : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ}, Poly Q.all G → Poly Q.all W →
    (∀ j, UnitsInput (β (Q.π j)) (R (Q.π j)) (G j) (W j)) →
    CTrial Q (fun i => parN (r i) (R i)) (fun i => parN (r i) (R i))
      fun j => unitsTrial (β (Q.π j)) (R (Q.π j)) (G j) (W j)
  law : ∀ {r β R} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W → (unitsTrial β R G W).HasLaw (units β R G W)
  /-- Every output is sorted. -/
  sorted : ∀ {r β R} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W → ∀ l ∈ (units β R G W).support, IsSorted l
  /-- Every output is a list of pairwise orthogonal nonzero unimodular summands. -/
  summands : ∀ {r β R} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W →
    ∀ l ∈ (units β R G W).support, UnitsOk G l
  /-- With probability at least `3/4` the output is the list of all indecomposable unimodular summands. -/
  complete : ∀ {r β R} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W →
    3 / 4 ≤ (units β R G W).prob {l | UnitsAll G l}

/-- Theorem 5.2. -/
theorem Sieve.units_spec [Extra] [Extra.Had] : UnitsSpec where
  size := CTrial.units
  law {r β R G W} h := by
    have law := thm_sieve.law (prep := h.prepInput.circuit (parKappa r R - 1)) (is_action h.form)
      (h.prepInput.mat_circuit ▸ h.prepInput.nsq_prepState) Elimination.basis
    rw [PrepInput.mat_circuit] at law
    rw [units_eq h, PMF.map_comp]
    exact (h.along.hasLaw law).bind fun L _ => hasLaw_readTrial G W L
  sorted h := by
    rw [units_eq h, PMF.support_map]
    rintro _ ⟨l, -, rfl⟩
    exact isSorted_sortBits l
  summands h := by
    rw [units_eq h, PMF.support_map, PMF.support_map]
    rintro _ ⟨_, ⟨L, -, rfl⟩, rfl⟩
    exact (unitsOk_readOut h.form L).perm h.form (perm_sortBits _).symm
  complete {r β R G W} h := by
    have two_le := two_le_parKappa h.one_le h.two_le
    have wide : R < 2 ^ (((parKappa r R - 1 : ℕ) : ℤ) - 1) :=
      (par_read h.one_le h.two_le).2.trans_eq (congrArg _ (by omega))
    have likely : (3 / 4 : ℝ) < 1 - 1 / 16 - 1 / 8 := by norm_num
    rw [units_eq h, PMF.pr_map, PMF.pr_map]
    refine likely.le.trans ((pr_listsLaw h).trans (PMF.pr_mono _ fun L generates => ?_))
    exact (unitsAll_readOut h.form h.short wide generates).perm (perm_sortBits _).symm

end QL
