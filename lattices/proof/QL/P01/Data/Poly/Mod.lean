/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Input.Ideals
public import QL.Algo.Field.Ideals
import QL.P01.Data.Input.Checks
import QL.P01.Data.Input.Place
import QL.P01.Data.Input.Bits
public import QL.P01.Data.Input.Basic
public import QLStatement.Base.Number.Quotients
import QL.P01.Data.Input.Entries
public import QL.NumberField.Place.Above

/-! # Polynomial time: ideals, modules and lattices over `𝓞_N` (after Definition C.2; Lemma C.6 (a)) -/

public section

set_option linter.unusedSectionVars false

namespace QL

open NumberField Matrix
open NumberFields (PiNear)

/-! ## Finitely generated modules are found by instance search -/

section FG
variable {E ι : Type} [Field E] [NumberField E] {M : HermitianLattice E ι} {X Y : Submodule (𝓞 E) (ι → E)}
  {𝔞 : FractionalIdealOf E}

theorem IsFG.of_le [i : IsFG Y] (e : X ≤ Y) : IsFG X := ⟨i.1.of_le e⟩

theorem IsFG.int {V : Type} [AddCommGroup V] [Module (𝓞 E) V] (X : Submodule (𝓞 E) V) [i : IsFG X] :
    (X.restrictScalars ℤ).FG := fg_restrictScalars i.1

instance (W : M.Saturated) : IsFG W.1 := .of_le W.2.le
instance (S : Submodule E (ι → E)) : IsFG (M.intersection S) := .of_le (M.intersection_le S)
instance [Fintype ι] {𝔞 : ι → FractionalIdealOf E} : IsFG (directSumOfIdeals 𝔞) := ⟨fg_directSumOfIdeals 𝔞⟩
instance [i : IsFG X] {𝔭 : Ideal (𝓞 E)} : IsFG (𝔭 • X) := ⟨Submodule.FG.smul (IsNoetherian.noetherian 𝔭) i.1⟩
instance {σ : Type} [Finite σ] {v : σ → ι → E} : IsFG (Submodule.span (𝓞 E) (Set.range v)) :=
  ⟨Submodule.fg_span (Set.finite_range v)⟩

end FG

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι κ : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
  {X Y : ∀ i, Submodule (ON (k i)) (ι i → EN (k i))}
  {𝔞 𝔟 : ∀ i, FractionalIdealOf (EN (k i))} {x : ∀ i, ι i → EN (k i)} {a : ∀ i, EN (k i)}
  {S : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))} {M : ∀ i, HermitianLattice (EN (k i)) (ι i)}

section Ideal
open FractionalIdeal
open Submodule hiding spanSingleton
variable {k : ℕ} {𝔞 : FractionalIdealOf (EN k)}

private theorem span_theta :
    span ℤ (Set.range fun j : Fin (2 ^ k) => theta k j) = (1 : Submodule (ON k) (EN k)).restrictScalars ℤ := by
  simpa using span_algebraMap_basis (A := EN k) (thetaInt k)

private theorem grp_sharp :
    span ℤ (Set.range fun j : Fin (2 ^ k) => (thetaSq j : ℚ)⁻¹ • theta k j) = NumberFields.grp (sharp (EN k)) := by
  refine Submodule.ext fun x => (mem_span_range_iff_exists_fun ℤ).trans (.trans ?_ mem_sharp_iff_coord.symm)
  have h (j : Fin (2 ^ k)) : (thetaSq j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (thetaSq_pos j).ne'
  have e (c : Fin (2 ^ k) → ℤ) :
      ∑ j, c j • (thetaSq j : ℚ)⁻¹ • theta k j = ofCoord fun j => c j * (thetaSq j : ℚ)⁻¹ := by
    simp [ofCoord, mul_smul, Int.cast_smul_eq_zsmul]
  simp only [e]
  constructor
  · rintro ⟨c, rfl⟩ j
    exact ⟨c j, by simp [mul_left_comm, h]⟩
  · intro hx
    choose c hc using hx
    exact ⟨c, coord_injective (funext fun j => by
      rw [coord_ofCoord, ← hc, mul_comm (thetaSq j : ℚ), mul_inv_cancel_right₀ (h j)])⟩

private theorem codifferent_eq :
    NumberFields.codifferent (EN k) = spanSingleton _ ((2 ^ k : ℕ) : EN k)⁻¹ * sharp (EN k) := by
  rw [sharp, finrank_EN, ← mul_assoc, spanSingleton_mul_spanSingleton, inv_mul_cancel₀ (by simp), spanSingleton_one,
    one_mul]

private theorem grp_codifferent :
    span ℤ (Set.range fun j : Fin (2 ^ k) => ((2 ^ k : ℕ) * thetaSq j : ℚ)⁻¹ • theta k j) =
      NumberFields.grp (NumberFields.codifferent (EN k)) := by
  have scaled (j : Fin (2 ^ k)) : ((2 ^ k : ℕ) * thetaSq j : ℚ)⁻¹ • theta k j =
      LinearMap.mulLeft ℤ ((2 ^ k : ℕ) : EN k)⁻¹ ((thetaSq j : ℚ)⁻¹ • theta k j) := by
    simp [Algebra.smul_def, mul_assoc, mul_left_comm]
  simp only [scaled]
  rw [Set.range_comp' (LinearMap.mulLeft ℤ ((2 ^ k : ℕ) : EN k)⁻¹), ← map_span, grp_sharp, codifferent_eq]
  exact Submodule.ext fun x => ⟨fun ⟨y, hy, e⟩ => mem_singleton_mul.2 ⟨y, hy, e.symm⟩,
    fun hx => have ⟨y, hy, e⟩ := mem_singleton_mul.1 hx; ⟨y, hy, e.symm⟩⟩

/-- Positive multiples of the `θ_j` are the HNF basis of the group that they span. -/
private theorem isHNFWith_smul_theta {c : Fin (2 ^ k) → ℚ} (pos : ∀ j, 0 < c j) :
    IsHNFWith (of fun j : Fin (2 ^ k) => qcoord (c j • theta k j)) id := by
  have entries : (of fun j : Fin (2 ^ k) => qcoord (c j • theta k j)) = diagonal c := by
    ext j l
    rw [of_apply, qcoord_eq_coord, coord_smul, ← thetaBasis_apply]
    simp [coord, Finsupp.single_apply, diagonal_apply, -thetaBasis_apply]
  exact entries ▸ ⟨strictMono_id, fun _ _ lt => diagonal_apply_ne' _ lt.ne, fun j => by simpa using pos j,
    fun j l lt => by simpa [diagonal_apply_ne _ lt.ne] using pos j⟩

theorem near_sharp : NumberFields.Near 1 (sharp (EN k)) := by
  refine .of_mem (a := 1) (b := 0) (d := 2) (m := 1) (by simp) (by simp) (fun x hx => ?_) fun _ => ?_
  · refine isIntegral_iff_coord.2 fun j => ?_
    obtain ⟨z, hz⟩ := mem_sharp_iff_coord.1 hx j
    rw [coord_natCast_mul]
    unfold thetaSq at hz
    split at hz
    exacts [⟨2 * z, by push_cast at *; linarith⟩, ⟨z, hz⟩]
  · refine mem_sharp_iff_coord.2 fun j => ?_
    obtain ⟨z, hz⟩ := isIntegral_iff_coord.1 (isIntegral_natCast (R := ℤ) (B := EN k) 1) j
    exact ⟨thetaSq j * z, by rw [hz]; push_cast; rfl⟩

private theorem near_codifferent : NumberFields.Near (2 ^ k + 1) (NumberFields.codifferent (EN k)) := by
  refine codifferent_eq ▸ NumberFields.Near.mul ?_ near_sharp
  rw [← spanSingleton_inv]
  refine .inv (.of_mem (a := 0) (d := 1) (by simp) ⟨k.two_pow_pos, Nat.lt_two_pow_self.le⟩ (fun x hx => ?_)
    fun _ => mem_spanSingleton_self ..)
  obtain ⟨z, rfl⟩ := (mem_spanSingleton _).1 hx
  simpa [Algebra.smul_def] using z.isIntegral_coe.mul (isIntegral_natCast (2 ^ k))

/-- The basis of a nonzero ideal, numbered by the coordinates. -/
private noncomputable def squareBasis (h : 𝔞 ≠ 0) (j : Fin (2 ^ k)) : EN k :=
  idealBasis 𝔞 (j.cast (zrk_ideal_eq h).symm)

private theorem ofFn_squareBasis (h : 𝔞 ≠ 0) : List.ofFn (squareBasis h) = List.ofFn (idealBasis 𝔞) :=
  (List.ofFn_congr (zrk_ideal_eq h) _).symm

private theorem isHNFWith_squareBasis (h : 𝔞 ≠ 0) : IsHNFWith (of fun j => qcoord (squareBasis h j)) id := by
  have square {r n} (e : r = n) {T : Matrix (Fin r) (Fin n) ℤ} (hT : IsHNF T) :
      IsHNFWith (T.submatrix (finCongr e.symm) id) id := by
    subst e
    exact isHNF_iff_id.1 hT
  have hermite : IsHNFWith (squareHNF h) id := square (zrk_ideal_eq h) (idealHNF_spec 𝔞).1
  have pos : (0 : ℚ) < idealDen 𝔞 := mod_cast idealDen_pos 𝔞
  have entries : (of fun j => qcoord (squareBasis h j)) = (idealDen 𝔞 : ℚ)⁻¹ • ratM (squareHNF h) :=
    Matrix.ext fun _ l => ((idealHNF_spec 𝔞).2.2 _ l).trans (div_eq_inv_mul ..)
  exact entries ▸ (IsHNFWith.smul_iff (inv_pos.2 pos)).2
    ((IsHNFWith.map_iff Int.cast_strictMono Int.cast_zero).2 hermite)

section Sum
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] {𝔞 : ι → FractionalIdealOf (EN k)} (ne : ∀ j, 𝔞 j ≠ 0)

/-- The basis of one summand `𝔞_j e_j`. -/
private noncomputable def block (a : Fin (Enumeration.card ι)) (l : Fin (2 ^ k)) : ι → EN k :=
  Pi.single (Enumeration.equiv ι a) (squareBasis (ne (Enumeration.equiv ι a)) l)

/-- The bases of the summands, one after the other. -/
private noncomputable def blocks (p : Fin (Enumeration.card ι * 2 ^ k)) : ι → EN k := block ne p.divNat p.modNat

omit [Fintype ι] in
private theorem isHNFWith_blocks : IsHNFWith (of fun p => qcoord (blocks ne p)) id := by
  have entry (p q : Fin (Enumeration.card ι * 2 ^ k)) : qcoord (blocks ne p) q =
      if p.divNat = q.divNat then qcoord (squareBasis (ne (Enumeration.equiv ι q.divNat)) p.modNat) q.modNat
        else 0 := by
    change qcoord (blocks ne p (Enumeration.equiv ι q.divNat)) q.modNat = _
    split_ifs with same
    · rw [blocks, same, block, Pi.single_eq_same]
    · rw [blocks, block, Pi.single_eq_of_ne' ((Enumeration.equiv ι).injective.ne same), map_zero, Pi.zero_apply]
  have inside {p q : Fin (Enumeration.card ι * 2 ^ k)} (lt : p < q) (same : p.divNat = q.divNat) :
      p.modNat < q.modNat := by
    have quotients : p.1 / 2 ^ k = q.1 / 2 ^ k := congrArg Fin.val same
    have left := Nat.div_add_mod p (2 ^ k)
    have right := Nat.div_add_mod q (2 ^ k)
    rw [quotients] at left
    exact show p.1 % 2 ^ k < q.1 % 2 ^ k by omega
  have diagonal (p : Fin (Enumeration.card ι * 2 ^ k)) := (entry p p).trans (ite_eq_left rfl)
  have summand a := isHNFWith_squareBasis (ne a)
  refine ⟨strictMono_id, fun p q lt => (entry p q).trans ?_,
    fun p => ((summand _).pos _).trans_eq (diagonal p).symm, fun p q lt => ?_⟩
  · exact ite_eq_right_iff.2 fun same => (summand _).zero _ _ (inside lt same.symm)
  · rw [of_apply, of_apply, id, entry q p, diagonal p]
    split_ifs with same
    exacts [(summand _).above _ _ (inside lt same), ⟨le_rfl, (summand _).pos _⟩]

omit [Fintype ι] in
private theorem ofFn_blocks : List.ofFn (blocks ne) =
    (Enumeration.list : List ι).flatMap fun j => (List.ofFn (idealBasis (𝔞 j))).map (Pi.single j : _ → ι → EN k) := by
  rw [List.ofFn_mul, ← List.ofFn_get Enumeration.list, List.flatMap, List.map_ofFn]
  refine congrArg (List.flatten <| List.ofFn ·) (funext fun a => ?_)
  refine .trans ?_ (List.map_ofFn.symm.trans (congrArg _ (ofFn_squareBasis (ne (Enumeration.equiv ι a)))))
  refine congrArg _ (funext fun j => ?_)
  have parts (p : Fin (Enumeration.card ι * 2 ^ k)) (e : p.1 = a * 2 ^ k + j) : p.divNat = a ∧ p.modNat = j :=
    Prod.ext_iff.1 (finProdFinEquiv.symm_apply_eq.2 (Fin.ext (b := finProdFinEquiv (a, j))
      (e.trans (by rw [finProdFinEquiv_apply_val, add_comm, mul_comm]))))
  rw [blocks, (parts _ rfl).1, (parts _ rfl).2]
  rfl

include ne in
/-- Definition C.2: the `ℤ`-basis that the bases of the `𝔞_j` define is the HNF basis of `⨁ 𝔞_j e_j`. -/
private theorem ofFn_zb_idealPi : List.ofFn (zb (directSumOfIdeals 𝔞)) =
    (Enumeration.list : List ι).flatMap fun j => (List.ofFn (idealBasis (𝔞 j))).map (Pi.single j : _ → ι → EN k) := by
  have spans : span ℤ (Set.range (blocks ne)) = (directSumOfIdeals 𝔞).restrictScalars ℤ := by
    refine .trans ?_ (iSup_map_single (R := ℤ) (p := fun j => (𝔞 j : Submodule (ON k) (EN k)).restrictScalars ℤ))
    refine .trans ?_ (iSup_congr fun j => congrArg (Submodule.map _) (span_int_zb (fg_coe_ideal (𝔞 j))))
    simp only [map_span, ← span_iUnion]
    refine congrArg _ (Set.ext fun x => (List.mem_ofFn' ..).symm.trans ?_)
    simp [ofFn_blocks]
  exact (spans ▸ ofFn_zBasis_of_isHNFWith (isHNFWith_blocks ne) :).trans (ofFn_blocks ne)

end Sum

end Ideal

/-! ## Heights over `E` and heights of coordinates -/

section Size
variable {k m n : ℕ} {ι : Type} {S : EN k → Prop} {𝔞 : FractionalIdealOf (EN k)}

private theorem exists_qcoord_eq [Enumeration ι] (x : ι → EN k) (a j) : ∃ p, qcoord x p = coord (x a) j := by
  refine ⟨finProdFinEquiv ((Enumeration.equiv ι).symm a, j), ?_⟩
  have e := Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply ((Enumeration.equiv ι).symm a, j))
  change coord (x (Enumeration.equiv ι (Fin.divNat _))) (Fin.modNat _) = _
  rw [show Fin.divNat _ = _ from e.1, show Fin.modNat _ = _ from e.2, Equiv.apply_symm_apply]

theorem HtOn.coordHt (h : HtOn m S) {s : Set (EN k)} (e : ∀ x ∈ s, S x) : CoordHt (m + 1) s :=
  h.coord_slack.mono fun _ ⟨x, hx, j, eq⟩ => ⟨x, j, e x hx, eq⟩

theorem HtOn.coordHt_vec [Enumeration ι] (h : HtOn m S) {s : Set (ι → EN k)} (e : ∀ x ∈ s, ∀ a, S (x a)) :
    CoordHt (m + 1) s :=
  coordHt_pi.2 (h.coordHt fun _ ⟨x, hx, a, eq⟩ => eq ▸ e x hx a)

theorem CoordHt.htOn {s : Set (EN k)} (h : CoordHt m s) : HtOn (2 ^ k + m) (· ∈ s) :=
  (HtOn.of_coord (K := EN k) h).mono fun x hx j => ⟨x, hx, j, rfl⟩

theorem CoordHt.htOn_vec [Enumeration ι] {s : Set (ι → EN k)} (h : CoordHt m s) :
    HtOn (2 ^ k + m) fun y => ∃ x ∈ s, ∃ a, y = x a := (coordHt_pi.1 h).htOn

/-- The entries of a list of vectors. -/
theorem htOn_entries [Enumeration ι] [Enc ι] (l : List (ι → EN k)) :
    HtOn (leafCount l) fun y => ∃ x ∈ l, ∃ a, y = x a :=
  ((HtOn.list (l.flatMap (Enumeration.list.map ·))).of_le (leafCount_flatMap_le leafCount_values_le l)).mono
    fun _ ⟨x, hx, a, e⟩ => List.mem_flatMap.2 ⟨x, hx, e ▸ List.mem_map_of_mem (Enumeration.complete a)⟩

theorem htOn_zb [Enumeration ι] [Enc ι] (X : Submodule (ON k) (ι → EN k)) :
    HtOn (leafCount X) fun y => ∃ j a, y = zb X j a :=
  ((htOn_entries (List.ofFn (zb X))).of_le (Nat.le_add_left ..)).mono
    fun _ ⟨j, a, e⟩ => ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, a, e⟩

variable {𝔞 : ι → FractionalIdealOf (EN k)}

/-- The height of the projector onto the orthogonal complement of the rows. -/
theorem Ht.one_sub_projOf_span [Fintype ι] [DecidableEq ι] {κ : Type} [Enumeration κ] {A : Matrix κ ι (EN k)}
    (h : Ht m A) : Ht (16 * 2 ^ k * (Fintype.card ι * (m + Fintype.card ι)) + 4 * (m + Fintype.card ι) + 1)
      (1 - projOf (Submodule.span (EN k) (Set.range A.row))) :=
  ((h.mono (Nat.le_add_right ..)).projOf_span (Nat.le_add_left ..)).one_sub

/-- The images of a family of vectors under a matrix. -/
theorem Ht.coordHt_mulVec [Enumeration ι] {ι' κ : Type} [Fintype ι'] {A : Matrix ι ι' (EN k)} {g : κ → ι' → EN k}
    (h : Ht m A) (h' : Ht n (of g)) : CoordHt (m + n + Fintype.card ι' + 1) (Set.range fun j => A *ᵥ g j) :=
  (HtOn.dot h h' Nat.lt_two_pow_self.le).coordHt_vec
    (Set.forall_mem_range.2 fun j a => ⟨_, _, fun b => ⟨a, b, rfl⟩, fun b => ⟨j, b, rfl⟩, rfl⟩)

theorem piNear_bits [Fintype ι] (ne : ∀ j, 𝔞 j ≠ 0) : PiNear (bits 𝔞) 𝔞 :=
  .of_forall fun j => (near_bits (𝔞 j)).pi (ne j)

theorem NumberFields.PiNear.ne_zero (h : PiNear m 𝔞) (j) : 𝔞 j ≠ 0 := fun zero => by
  obtain ⟨q, ⟨pos, -⟩, between⟩ := h
  have mem := (between j).mul_mem pos isIntegral_one
  rw [zero, FractionalIdeal.mem_zero_iff, mul_one, Nat.cast_eq_zero] at mem
  exact pos.ne' mem

theorem NumberFields.PiNear.htOn (h : PiNear m 𝔞) : HtOn (2 ^ k + m) fun x => ∃ j l, x = QL.idealBasis (𝔞 j) l := by
  obtain ⟨q, ⟨pos, le⟩, between⟩ := id h
  refine ⟨q, pos, le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)), ?_⟩
  rintro _ ⟨j, l, rfl⟩
  obtain ⟨_, -, -, tame⟩ := (h.znear j).coordHt_of_order.htOn
  exact ⟨(between j).up _ (zb_mem (fg_coe_ideal _) l), (tame _ ⟨l, rfl⟩).nrm⟩

variable [Enumeration ι] [Fintype ι]

/-- The HNF basis of a module between `t M` and `M`, for `M = ⨁ 𝔞_j e_j`. -/
theorem NumberFields.PiNear.coordHt_between (h : PiNear m 𝔞) {X : Submodule (ON k) (ι → EN k)} (fg : X.FG)
    (le : X ≤ directSumOfIdeals 𝔞) {t : ℕ} (pos : 0 < t) (ht : t ≤ 2 ^ n) (ge : ∀ x ∈ directSumOfIdeals 𝔞, t • x ∈ X) :
    CoordHt (m + n) (Set.range (zb X)) := by
  obtain ⟨d, ⟨d_pos, hd⟩, h⟩ := h
  replace fg := fg_restrictScalars fg
  refine coordHt_zBasis fg ((Nat.le_of_dvd d_pos (zDen_dvd fg fun x hx p => ?_)).trans
    (hd.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)))) fun j l => ?_
  · exact (coord_natCast_mul d _ _ ▸
      isIntegral_iff_coord.1 ((h _).up _ (mem_directSumOfIdeals.1 (le hx) _)) _ :)
  refine (abs_zBasis_le_of_mul_mem fg (Nat.mul_pos d_pos pos) (fun v hv => ?_) j l).trans
    (mod_cast pow_add 2 m n ▸ Nat.mul_le_mul hd ht)
  refine mul_nsmul v d t ▸ ge _ (mem_directSumOfIdeals.2 fun a => ?_)
  have int : IsIntegral ℤ (v a) := isIntegral_iff_coord.2 fun j =>
    have ⟨p, hp⟩ := exists_qcoord_eq v a j
    hp ▸ hv p
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact (h a).mul_mem d_pos int

theorem NumberFields.PiNear.coordHt (h : PiNear m 𝔞) : CoordHt m (Set.range (zb (directSumOfIdeals 𝔞))) :=
  h.coordHt_between (n := 0) (fg_directSumOfIdeals 𝔞) le_rfl one_pos le_rfl fun x hx => by rwa [one_nsmul]

end Size

section Small
variable {b : Γ.ι → ℕ} (hk : PolyU Γ fun i => 2 ^ k i) (hb : PBd Γ b)
include hk hb

/-- An ideal is small if the numbers in its encoding are. -/
private theorem Small.idealEnc {e : Γ.ι → ℕ} (he : PBd Γ e) : Small Γ (fun i => FractionalIdealOf (EN (k i))) fun i 𝔞 =>
    idealDen 𝔞 ≤ 2 ^ b i ∧ ∀ a j, |idealHNF 𝔞 a j| ≤ 2 ^ e i := by
  obtain ⟨_, hd, den⟩ := Small.nat_le_two_pow hb
  obtain ⟨_, hz, row⟩ := Small.finPi hk.bd (.int_abs_le_two_pow he)
  refine .of_le (hd.add ((PolyEnum.fin hk).leafCount.add (hk.bd.mul hz))) fun i 𝔞 ⟨den_le, entries⟩ => ?_
  refine add_le_add (den i _ den_le) ((leafCount_fun_le (idealHNF 𝔞) fun a => row i _ (entries a)).trans ?_)
  rw [Enumeration.card_fin]
  exact add_le_add (leafCount_finRange_mono (zrk_ideal_le 𝔞)) (Nat.mul_le_mul_right _ (zrk_ideal_le 𝔞))

/-- An ideal is small if its basis has small height. -/
private theorem Small.ideal : Small Γ (fun i => FractionalIdealOf (EN (k i))) fun i 𝔞 =>
    CoordHt (b i) (Set.range (idealBasis 𝔞)) := by
  refine (Small.idealEnc hk hb (hb.add hb)).mono fun i 𝔞 h => ?_
  have den_le : idealDen 𝔞 ≤ 2 ^ b i :=
    (congrArg zDen (span_int_zb (fg_coe_ideal 𝔞))).ge.trans (h.zDen_le (Submodule.fg_span (Set.finite_range _)))
  refine ⟨den_le, fun a j => (Int.cast_le (R := ℚ)).1 ?_⟩
  have pos : (0 : ℚ) < idealDen 𝔞 := mod_cast idealDen_pos 𝔞
  have entry := (eq_div_iff pos.ne').1 ((idealHNF_spec 𝔞).2.2 a j)
  push_cast
  rw [← entry, abs_mul, abs_of_pos pos, pow_add]
  exact mul_le_mul (h.abs_le _ ⟨a, rfl⟩ j) (mod_cast den_le) pos.le (by positivity)

theorem Small.idealNear : Small Γ (fun i => FractionalIdealOf (EN (k i))) fun i => NumberFields.Near (b i) :=
  (Small.ideal hk hb).mono fun _ _ => NumberFields.Near.coordHt

/-- Proof of C.8 (a), last sentence: ideals of small height are small, by C.1 (a) (`IdealHt.le`). -/
theorem Small.idealHt : Small Γ (fun i => FractionalIdealOf (EN (k i))) fun i => IdealHt (b i) :=
  (Small.idealEnc hk hb (by poly)).mono fun _ _ h => ⟨h.le.1, fun a j =>
    (h.le.2 a j).trans (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right Nat.lt_two_pow_self.le _))⟩

end Small

namespace Poly

/-! ## What is read off an encoding -/

@[poly] theorem restrictScalars_int (hX : Poly Γ X) : Poly Γ fun i => (X i).restrictScalars ℤ := hX
@[poly] theorem idealDen (h : Poly Γ 𝔞) : Poly Γ fun i => idealDen (𝔞 i) := h.hd
@[poly] theorem idealHNF (h : Poly Γ 𝔞) : Poly Γ fun i => idealHNF (𝔞 i) := h.tl

private theorem of_int {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ON (k i)) (V i)]
    [∀ i, ZGen (V i)] [∀ i, LawfulZGen (V i)] [∀ i, Enc (V i)] {W : ∀ i, Submodule ℤ (V i)}
    {I : ∀ i, Submodule (ON (k i)) (V i)} (h : Poly Γ W)
    (e : ∀ i, W i = (I i).restrictScalars ℤ) : Poly Γ I := h.congr e

/-! ## Ideals -/

/-- An ideal is encoded from the HNF basis of its additive group. -/
theorem ideal_of_grp {A : ∀ i, Submodule ℤ (EN (k i))} (h : Poly Γ A) (e : ∀ i, A i = NumberFields.grp (𝔞 i)) :
    Poly Γ 𝔞 := by
  replace h : Poly Γ fun i => NumberFields.grp (𝔞 i) := h.congr e
  have hd : Poly Γ fun i => QL.idealDen (𝔞 i) := zDen h fun _ => NumberFields.fg_grp _
  have rows := h.zBasis.fun_map (φ := fun i => QL.zNum (QL.idealDen (𝔞 i))) (zNum hd.weaken var)
  refine resize_small (hd.mk (rows.congr fun i => ?_))
    (.ideal (TableAlg.enum_dim h.zsub_zero.ring_one_of).un h.leafCount)
    fun i => coordHt_leafCount (V := fun i => EN (k i)) (NumberFields.fg_grp (𝔞 i))
  exact funext fun a =>
    zDiv_injective (idealDen_pos _) (zDiv_zNum (NumberFields.fg_grp _) ((isBasis_zBasis (NumberFields.fg_grp _)).mem a))

variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

private theorem theta_family : Poly Γ fun i (j : Fin (2 ^ k i)) => theta (k i) j := by poly

@[poly] theorem idealBasis (h : Poly Γ 𝔞) : Poly Γ fun i => idealBasis (𝔞 i) :=
  have computed := h.idealHNF.rows.fun_map (φ := fun i => QL.zDiv (EN (k i)) (QL.idealDen (𝔞 i)))
    (zDiv (en_one hk).ring_zero.weaken h.idealDen.weaken var)
  have height i := (near_bits (𝔞 i)).coordHt
  computed.resize_small (.finPi (hk.bd.of_le fun _ => zrk_ideal_le _)
    (.coords (en_one hk).ring_zero hk.bd h.bits_bd h.bits_bd)) fun i a j =>
      ⟨(height i).den_le _ ⟨a, rfl⟩ j, (height i).abs_le _ ⟨a, rfl⟩ j⟩

private theorem ideal_grp (h : Poly Γ 𝔞) : Poly Γ fun i => NumberFields.grp (𝔞 i) :=
  (en_one hk).ring_zero.mk (idealBasis hk h).ofFn_fun

/-- The number of rows of the HNF basis. -/
private theorem ideal_rank (h : Poly Γ 𝔞) : PolyU Γ fun i => zrk (𝔞 i : Submodule (ON (k i)) (EN (k i))) :=
  h.idealHNF.enum_of_matrix.un.resize_small (.un hk.bd) fun _ => zrk_ideal_le _

theorem enum_idealBasis (h : Poly Γ 𝔞) :
    PolyEnum Γ fun i => Fin (zrk (𝔞 i : Submodule (ON (k i)) (EN (k i)))) :=
  .fin (ideal_rank hk h)

omit hk in
instance _root_.QL.pIdeal_EN {ι : Type} {k : ι → ℕ} : NumberFields.PIdeal fun i => EN (k i) where
  grp _ _ h1 := ideal_grp (TableAlg.enum_dim h1).un
  of_grp _ _ h := ideal_of_grp h fun _ => rfl
  near _ _ _ h := ⟨_, h.bits_bd, fun _ => near_bits _⟩
  small _ _ h1 := Small.idealNear (TableAlg.enum_dim h1).un

/-- An ideal whose HNF basis consists of multiples of the `θ_j` is written down. -/
private theorem ideal_of_diagonal {c : ∀ i, Fin (2 ^ k i) → ℚ} {m : Γ.ι → ℕ}
    (hc : Poly (Γ.all fun i => Fin (2 ^ k i)) fun p => c p.1 p.2.1) (pos : ∀ i j, 0 < c i j) (hm : PBd Γ m)
    (near : ∀ i, NumberFields.Near (m i) (𝔞 i))
    (e : ∀ i, Submodule.span ℤ (Set.range fun j : Fin (2 ^ k i) => c i j • theta (k i) j) = NumberFields.grp (𝔞 i)) :
    Poly Γ 𝔞 :=
  have h0 := (en_one hk).ring_zero
  have family : Poly Γ fun i (j : Fin (2 ^ k i)) => c i j • theta (k i) j :=
    lam (.fin hk) (TableAlg.poly_smul hc (en_theta hk.weaken var.fin_val))
  have basis : Poly Γ fun i => List.ofFn (QL.zBasis (NumberFields.grp (𝔞 i))) := family.ofFn_fun.congr fun i => by
    rw [← e i]
    exact (ofFn_zBasis_of_isHNFWith (V := EN (k i)) (isHNFWith_smul_theta (pos i))).symm
  have group : Poly Γ fun i => NumberFields.grp (𝔞 i) := h0.mk basis
  have written : Poly Γ 𝔞 := ideal_of_grp
    (group.resize_small (.basis h0 hk.bd hm) fun i => ⟨NumberFields.fg_grp _, (near i).coordHt⟩) fun _ => rfl
  written.resize_small (.idealNear hk hm) near

@[poly high] theorem ideal_one : Poly Γ fun i => (1 : FractionalIdealOf (EN (k i))) :=
  ideal_of_diagonal hk (c := fun _ _ => 1) (const 1) (fun _ _ => one_pos) (.const 0) (fun _ => .one)
    fun _ => by simp only [one_smul, span_theta, NumberFields.grp, FractionalIdeal.coe_one]

/-- Lemma 15.2 (b): the basis `θ_j / tr(θ_j²)` of `𝓞^♯`. -/
@[poly] theorem sharp : Poly Γ fun i => sharp (EN (k i)) :=
  ideal_of_diagonal hk (c := fun _ j => (QL.thetaSq j : ℚ)⁻¹) var.fin_val.thetaSq.rat_natCast.rat_inv
    (fun _ _ => by positivity) (.const 1) (fun _ => near_sharp) fun _ => grp_sharp

/-- The dual `𝓞^♯ / N` of `𝓞` for the trace form. -/
@[poly] theorem codifferent : Poly Γ fun i => NumberFields.codifferent (EN (k i)) :=
  ideal_of_diagonal hk (c := fun i j => ((2 ^ k i : ℕ) * QL.thetaSq j : ℚ)⁻¹)
    (hk.toPoly.rat_natCast.weaken.rat_mul var.fin_val.thetaSq.rat_natCast).rat_inv
    (fun _ _ => by positivity) (hk.bd.add (.const 1)) (fun _ => near_codifferent) fun _ => grp_codifferent

@[poly high] theorem ideal_mul (h : Poly Γ 𝔞) (h' : Poly Γ 𝔟) : Poly Γ fun i => 𝔞 i * 𝔟 i :=
  (NumberFields.poly_ideal_mul_of_dim (en_one hk) (hk.bd.add (.const 1)) (fun _ => le_rfl) (.fin hk) h
    h').resize_small (.idealNear hk (h.bits_bd.add h'.bits_bd)) fun _ => (near_bits _).mul (near_bits _)

theorem ideal_inv_of (hc : Poly Γ fun i => NumberFields.codifferent (EN (k i))) (h : Poly Γ 𝔞) :
    Poly Γ fun i => (𝔞 i)⁻¹ :=
  (NumberFields.poly_inv_of_dim (en_one hk) (hk.bd.add (.const 1)) (fun _ => le_rfl) (.fin hk) hc
    ⟨_, hk.bd.add (.const 1), fun _ => near_codifferent⟩ h).resize_small (.idealNear hk h.bits_bd)
    fun _ => (near_bits _).inv

@[poly high] theorem ideal_inv (h : Poly Γ 𝔞) : Poly Γ fun i => (𝔞 i)⁻¹ := ideal_inv_of hk (codifferent hk) h

/-- The partial products have few bits, as their heights add. -/
@[poly high] theorem ideal_list_prod {l : ∀ i, List (FractionalIdealOf (EN (k i)))} (hl : Poly Γ l) :
    Poly Γ fun i => (l i).prod := by
  refine (foldl (f := fun _ => (· * ·)) hl (ideal_one hk) (by poly)
    ((Small.idealHt hk hl.bits_bd).mono ?_)).congr fun _ => List.prod_eq_foldl.symm
  rintro i _ ⟨u, v, e, rfl⟩
  rw [← List.prod_eq_foldl]
  exact (IdealHt.list_prod u).mono (by simp [e, bits_list])

@[poly high] theorem ideal_pow {n : Γ.ι → ℕ} (h : Poly Γ 𝔞) (hn : PolyU Γ n) : Poly Γ fun i => 𝔞 i ^ n i :=
  (ideal_list_prod hk (list_replicate hn h)).congr fun _ => List.prod_replicate ..

@[poly] theorem coe_prime2 : Poly Γ fun i => (prime2 (k i) : FractionalIdealOf (EN (k i))) :=
  (NumberFields.poly_spanIdeal_of_dim (en_one hk) (hk.bd.add (.const 1)) (fun _ => le_rfl) (.fin hk)
    (((en_one hk).ring_ofNat.ring_sub (en_theta hk (const 1))).vecCons .vecEmpty) .const).congr fun _ => by
      rw [prime2, FractionalIdeal.coeIdeal_span_singleton, map_sub, map_ofNat]
      simp [NumberFields.spanIdeal]
      rfl

@[poly] theorem ideal_prod {𝔞 : ∀ i, ι i → FractionalIdealOf (EN (k i))} (h : Poly Γ 𝔞) : Poly Γ fun i => ∏ j, 𝔞 i j :=
  (ideal_list_prod hk h.values).congr fun _ => by
    rw [← Enumeration.toFinset_list, List.prod_toFinset _ Enumeration.nodup]

/-! ## Modules -/

theorem vec_zero (hι : PolyEnum Γ ι) : Poly Γ fun i => (0 : ι i → EN (k i)) := by poly

variable (hι : PolyEnum Γ ι)
include hι

omit [∀ i, Enc.Injective (ι i)] in
theorem _root_.QL.PBd.vec_dim : PBd Γ fun i => QCoord.dim (ι i → EN (k i)) := hι.enumCard.bd.mul hk.bd

omit [∀ i, Enc.Injective (ι i)] in
theorem enum_vec_dim : PolyEnum Γ fun i => Fin (QCoord.dim (ι i → EN (k i))) := .fin (hι.enumCard.un_mul hk)

omit hk hι in
@[poly] theorem zb (hX : Poly Γ X) : Poly Γ fun i => zb (X i) := zBasis hX.restrictScalars_int

omit [∀ i, Enc.Injective (ι i)] in
theorem _root_.QL.PBd.zrk : PBd Γ fun i => zrk (X i) := (PBd.vec_dim hk hι).of_le fun _ => finrank_le_qdim _

/-- The index set of the basis, with the bound that the dimension gives. -/
theorem enum_zrk (hX : Poly Γ X) : PolyEnum Γ fun i => Fin (zrk (X i)) :=
  .fin ((un_zrank hX.restrictScalars_int).resize (PBd.zrk (X := X) hk hι).leafCount_un)

omit hk hι in
private theorem en_smul_vec : PolySMul Γ (fun i => EN (k i)) fun i => ι i → EN (k i) :=
  smul_vec var.fst var.snd

/-- The space that vectors with entries of height `m` span. -/
theorem span_rows {v : ∀ i, κ i → ι i → EN (k i)} {m : Γ.ι → ℕ} (hκ : PolyEnum Γ κ) (hv : Poly Γ v) (hm : PBd Γ m)
    (h : ∀ i, Ht (m i) (of (v i))) : Poly Γ fun i => Submodule.span (EN (k i)) (Set.range (v i)) :=
  have card := hι.card_bd
  have height i := ((h i).mono (Nat.le_add_right _ (Fintype.card (ι i)))).projOf_span (Nat.le_add_left ..)
  of_projOf (resize_ht (en_one hk) hι hι (by poly) height (span_range (en_one hk) hι hv hκ ⟨_, hm, h⟩).projOf)
    fun _ => rfl

/-- The relations between vectors whose coordinates have height `m`. -/
theorem vec_relations {n m : Γ.ι → ℕ} {g : ∀ i, Fin (n i) → ι i → EN (k i)} (hn : PolyEnum Γ fun i => Fin (n i))
    (count : PBd Γ n) (hg : Poly Γ g) (hm : PBd Γ m) (h : ∀ i, CoordHt (m i) (Set.range (g i))) :
    Poly Γ fun i => LinearMap.ker (QL.latticePoint (g i)) :=
  have h0 := vec_zero hk hι
  have dim := PBd.vec_dim hk hι
  have short := hg.resize_small (.finPi count (.coords h0 dim hm hm)) fun i l j =>
    ⟨(h i).den_le _ ⟨l, rfl⟩ j, (h i).abs_le _ ⟨l, rfl⟩ j⟩
  relations_of_ht h0 dim hn count short hm h (enum_vec_dim hk hι)

/-- A module from generators of its additive group; their height bounds the sizes. -/
private theorem mod_of_span {g : ∀ i, κ i → ι i → EN (k i)} {m : Γ.ι → ℕ}
    (count : PBd Γ fun i => Enumeration.card (κ i)) (hg : Poly Γ g) (hm : PBd Γ m) (height : ∀ i, Ht (m i) (of (g i)))
    (e : ∀ i, Submodule.span ℤ (Set.range (g i)) = (X i).restrictScalars ℤ) : Poly Γ X :=
  have h0 := vec_zero hk hι
  have dim := PBd.vec_dim hk hι
  have bits := hm.add (.const 1)
  have coords i : CoordHt _ {x | x ∈ Enumeration.list.map (g i)} :=
    (height i).coordHt_vec (List.forall_mem_map.2 fun j _ a => ⟨j, a, rfl⟩)
  have short := hg.values.resize_small ((Small.coords h0 dim bits bits).list count) fun i =>
    ⟨(List.length_map _).le, fun x hx j => ⟨(coords i).den_le x hx j, (coords i).abs_le x hx j⟩⟩
  (zspan_list_of_ht h0 dim short (count.of_le fun _ => (List.length_map _).le) bits coords
    (enum_vec_dim hk hι)).of_int fun i => (congrArg _ (Set.ext fun _ => by simp)).trans (e i)

/-- The module that vectors with entries of height `m` span. -/
theorem mod_span_of_ht {v : ∀ i, κ i → ι i → EN (k i)} {m : Γ.ι → ℕ} (hv : Poly Γ v)
    (count : PBd Γ fun i => Enumeration.card (κ i)) (hm : PBd Γ m) (h : ∀ i, Ht (m i) (of (v i))) :
    Poly Γ fun i => Submodule.span (ON (k i)) (Set.range (v i)) :=
  mod_of_span hk hι ((hk.bd.mul count).of_le (by simp [Enumeration.card_eq]))
    (en_smul_vec.products (theta_family hk) hv) ((PBd.const 1).add hm)
    (fun i => (htOn_theta.mul (h i)).ht fun p a => ⟨_, _, ⟨p.1, rfl⟩, ⟨p.2, a, rfl⟩, rfl⟩)
    fun _ => (span_smul_eq span_theta rfl).trans (congrArg _ (Submodule.one_smul _))

@[poly] theorem mod_span_range {v : ∀ i, κ i → ι i → EN (k i)} (hv : Poly Γ v) :
    Poly Γ fun i => Submodule.span (ON (k i)) (Set.range (v i)) :=
  mod_span_of_ht hk hι hv hv.enum_of_fun.enumCard.bd hv.leafCount fun i => .of_leafCount (of (v i))

/-- The module `⨁ 𝔞_j e_j` is written down from the bases of the `𝔞_j`. -/
theorem idealPi_of_near {𝔞 : ∀ i, ι i → FractionalIdealOf (EN (k i))} {m : Γ.ι → ℕ}
    (card : PBd Γ fun i => Enumeration.card (ι i)) (h : Poly Γ 𝔞) (hm : PBd Γ m) (near : ∀ i, PiNear (m i) (𝔞 i)) :
    Poly Γ fun i => directSumOfIdeals (𝔞 i) := by
  have dim : PBd Γ fun i => QCoord.dim (ι i → EN (k i)) := card.mul hk.bd
  have h0 := vec_zero hk hι
  let gens i :=
    ((Enumeration.list : List (ι i)).map fun j => (⟨j, 𝔞 i j⟩ : Σ _ : ι i, FractionalIdealOf (EN (k i)))).flatMap
    fun p => (List.ofFn (QL.idealBasis p.2)).map (Pi.single p.1 : _ → ι i → EN (k i))
  have hl : Poly Γ gens := list_flatMap h.graph (list_map (zgen_list (ideal_grp hk.weaken (PolyT.tl var)))
    (update h0.weaken⁺ (PolyT.hd var.weaken) var))
  have basis : Poly Γ fun i => List.ofFn (QL.zb (QL.directSumOfIdeals (𝔞 i))) := hl.congr fun i =>
    (List.flatMap_map ..).trans (ofFn_zb_idealPi (near i).ne_zero).symm
  have group : Poly Γ fun i => (QL.directSumOfIdeals (𝔞 i)).restrictScalars ℤ := h0.mk basis
  exact group.resize_small (.basis h0 dim hm) fun i =>
    ⟨fg_restrictScalars (fg_directSumOfIdeals _), (near i).coordHt⟩

@[poly] theorem idealPi {𝔞 : ∀ i, ι i → FractionalIdealOf (EN (k i))} (h : Poly Γ 𝔞) (ne : ∀ i j, 𝔞 i j ≠ 0) :
    Poly Γ fun i => directSumOfIdeals (𝔞 i) :=
  idealPi_of_near hk hι hι.enumCard.bd h h.bits_bd fun i => piNear_bits (ne i)

variable [∀ i, IsFG (X i)] [∀ i, IsFG (Y i)]

@[poly] theorem mod_sup (hX : Poly Γ X) (hY : Poly Γ Y) : Poly Γ fun i => X i ⊔ Y i := by
  refine (zspan_list_of_ht (vec_zero hk hι) (.vec_dim hk hι)
    (hX.restrictScalars_int.zgen_list.list_append hY.restrictScalars_int.zgen_list)
    (((PBd.zrk (X := X) hk hι).add (.zrk (X := Y) hk hι)).of_le (by simp)) (by poly)
    (fun i => ((htOn_zb (X i)).union (htOn_zb (Y i))).coordHt_vec fun x hx a => ?_)
    (enum_vec_dim hk hι)).of_int fun i => ?_
  · obtain h | h := List.mem_append.1 hx <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
    exacts [.inl ⟨j, a, rfl⟩, .inr ⟨j, a, rfl⟩]
  · rw [Submodule.restrictScalars_sup]
    conv_rhs => rw [← span_ofFn_zgen (IsFG.int (X i)), ← span_ofFn_zgen (IsFG.int (Y i)), ← Submodule.span_union]
    exact congrArg _ (Set.ext fun _ => List.mem_append)

section Cut
variable {m : Γ.ι → ℕ} (hS' : ∀ i, Ht (m i) (1 - QL.projOf (S i)))
include hS'

omit hk hι [∀ i, Enc.Injective (ι i)] [∀ i, IsFG (X i)] in
/-- The components of the basis vectors of `X` that are orthogonal to `S`. -/
private theorem coordHt_defects (i) : CoordHt (m i + QL.leafCount (X i) + Fintype.card (ι i) + 1)
    (Set.range fun j => (1 - QL.projOf (S i)) *ᵥ QL.zb (X i) j) :=
  (hS' i).coordHt_mulVec (htOn_zb (X i))

omit hk hι hS' [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, IsFG (X i)] in
private theorem inf_ker_eq (i) :
    (X i).restrictScalars ℤ ⊓ LinearMap.ker ((1 - QL.projOf (S i)).mulVecLin.restrictScalars ℤ) =
    (X i ⊓ (S i).restrictScalars (ON (k i))).restrictScalars ℤ := by
  conv_rhs => rw [← ker_one_sub_projOf (S i)]
  rfl

/-- The height of the basis of `X ∩ S`, from the size of `X` and the height of the projector onto `S^⊥`. -/
theorem _root_.QL.exists_coordHt_inf (hX : PBd Γ fun i => QL.leafCount (X i)) (hm : PBd Γ m) : ∃ n, PBd Γ n ∧
    ∀ i, CoordHt (n i) (Set.range (QL.zb (X i ⊓ (S i).restrictScalars (ON (k i))))) := by
  have hd := PBd.vec_dim hk hι
  have rank := PBd.zrk (X := X) hk hι
  have height i := inf_ker_eq (X := X) (S := S) i ▸ (coordHt_leafCount (V := fun i => ι i → EN (k i))
    (IsFG.int (X i))).inf_ker (coordHt_defects (X := X) hS' i) (IsFG.int (X i))
  exact ⟨_, by poly, height⟩

/-- The intersection with a subspace, from the relations between the components orthogonal to it. -/
theorem mod_inf_of_ht (hX : Poly Γ X) (hS : Poly Γ S) (hm : PBd Γ m) :
    Poly Γ fun i => X i ⊓ (S i).restrictScalars (ON (k i)) := by
  have rank := PBd.zrk (X := X) hk hι
  have dim := PBd.vec_dim hk hι
  have card := hι.card_bd
  have basis := zb hX
  have away := resize_ht (en_one hk) hι hι hm hS' ((matrix_one (en_one hk) hι).matrix_sub hS.projOf)
  have relations := vec_relations hk hι (enum_zrk hk hι hX) rank
    (basis.fun_map (φ := fun i x => (1 - QL.projOf (S i)) *ᵥ x) (mulVec (.en_one hk.weaken) away.weaken var))
    (by poly) (coordHt_defects (X := X) hS')
  have vectors := relations.zgen.fun_map (φ := fun i z => latticePoint (QL.zb (X i)) z)
    (latPoint_fin hX.restrictScalars_int.zsub_zero.weaken basis.weaken var)
  have height i := (coordHt_leafCount (V := fun i => ι i → EN (k i)) (IsFG.int (X i))).combinations.htOn_vec.ht
    (A := of fun l => latticePoint (QL.zb (X i)) (QL.zgen _ l))
    fun l a => ⟨_, ⟨_, (coordHt_defects (X := X) hS' i).abs_ker_le l, rfl⟩, a, rfl⟩
  obtain ⟨_, hn, short⟩ := exists_coordHt_inf (X := X) hk hι hS' hX.leafCount hm
  have computed : Poly Γ fun i => X i ⊓ (S i).restrictScalars (ON (k i)) :=
    mod_of_span hk hι (rank.of_le fun _ => (Enumeration.card_fin _).trans_le
      ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℤ))) vectors (by poly) height fun i => by
      refine (map_eq_span_zgen .of_finite _).symm.trans (.trans ?_ (inf_ker_eq i))
      rw [← (isBasis_zgen (IsFG.int (X i))).range_latticePoint, ← Submodule.map_comap_eq, ← LinearMap.ker_comp]
      exact congrArg (Submodule.map _ <| LinearMap.ker ·) (LinearMap.ext fun z =>
        (map_latticePoint ((1 - QL.projOf (S i)).mulVecLin.restrictScalars ℤ) (QL.zb (X i)) z).symm)
  exact (computed.restrictScalars_int.resize_small (.basis (vec_zero hk hι) dim hn)
    fun i => ⟨(IsFG.int (X i)).of_le fun _ h => h.1, short i⟩).of_int fun _ => rfl

end Cut

omit hι in
@[poly high] theorem mod_inf_subspace (hX : Poly Γ X) (hS : Poly Γ S) :
    Poly Γ fun i => X i ⊓ (S i).restrictScalars (ON (k i)) :=
  mod_inf_of_ht hk hX.restrictScalars_int.zsub_zero.enum_of_fun (fun i => (Ht.of_leafCount (QL.projOf (S i))).one_sub)
    hX hS (hS.leafCount.add (.const 1))

@[poly] theorem prime2_smul (hX : Poly Γ X) : Poly Γ fun i => prime2 (k i) • X i :=
  have generator : Poly Γ fun i => 2 - theta (k i) 1 := (en_one hk).ring_ofNat.ring_sub (en_theta hk (const 1))
  mod_of_span hk hι ((PBd.zrk (X := X) hk hι).of_le fun _ => (Enumeration.card_fin _).le)
    ((zb hX).fun_map (φ := fun i y => (2 - theta (k i) 1) • y) (smul_vec generator.weaken var))
    (generator.leafCount.add hX.leafCount)
    (fun i => ((HtOn.elem (2 - theta (k i) 1)).mul (htOn_zb (X i))).ht fun j a => ⟨_, _, rfl, ⟨j, a, rfl⟩, rfl⟩)
    fun i => (map_eq_span_zgen (IsFG.int (X i)) (DistribSMul.toLinearMap ℤ _ (2 - thetaO (k i) 1))).symm.trans
      (by rw [prime2, Submodule.ideal_span_singleton_smul]; rfl)

/-! ## Lattices -/

variable {W : ∀ i, (M i).Saturated}

omit hk hι in
@[poly] theorem sat_val (hW : Poly Γ W) : Poly Γ fun i => (W i).1 := hW

/-- The module `⨁ 𝔞_j e_j` of a lattice that is given as in Definition C.2. -/
@[poly] theorem data_mod {U : ∀ i, LatData (EN (k i)) (ι i)} (hU : Poly Γ U) :
    Poly Γ fun i => (U i).lat.carrierModule :=
  idealPi hk hι (LatData.poly_ideal hU) fun i => (U i).ne

end Poly

end QL
