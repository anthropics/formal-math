/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.CoinsTime.Time
import QL.Poly.Tactic.Reuse.Keep
import QL.Num.Logs.Basic
import QL.P02.Sis.Trial
public import QL.P02.Coins.Law

/-! # Paper 2: step 3 of Algorithms 7.1 and 8.4 with draws, its law and its running time -/

public section

namespace QL.P02

open Real Matrix Common Alg Draw End

/-! ## The size of a solution -/

/-- An integer of absolute value at most `β` has a sign and at most `1 + lg(β + 1)` binary digits. -/
private theorem bits_le {x : ℤ} {β : ℝ} (le : |(x : ℝ)| ≤ β) : (1 + x.natAbs.size : ℕ) ≤ 2 + logb 2 (β + 1) := by
  have abs_le : (x.natAbs : ℝ) ≤ β := by simpa using le
  logs

/-- A vector of norm at most `β`, written with a sign and the binary digits for each entry. -/
private theorem sum_bits_le {ι : Type} [Fintype ι] {z : ι → ℤ} {β : ℝ} (le : √(∑ i, z i ^ 2 : ℤ) ≤ β) :
    (∑ i, (1 + (z i).natAbs.size) : ℕ) ≤ Fintype.card ι * (2 + logb 2 (β + 1)) := by
  have entry (i) : |(z i : ℝ)| ≤ β :=
    (abs_le_sqrt (mod_cast Finset.single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))).trans le
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => bits_le (entry i)

/-- PAPER. P02 Proposition A.4, end of the proof: a solution of `SIS_(n,m,q,β)` has at most `m (2 + lg(β + 1))` bits, a
sign and the binary digits for each entry. -/
theorem bits_sis_le {n m q : ℕ} {β : ℝ} {A z} (h : (SIS n m q β).IsSolution A z) :
    (∑ j, (1 + (z j).natAbs.size) : ℕ) ≤ m * (2 + logb 2 (β + 1)) := by
  simpa only [Fintype.card_fin] using sum_bits_le h.1

/-- PAPER. P02 Proposition A.4, end of the proof: a solution of `MSIS_(d,m,q,β)` has at most `N m (2 + lg(β + 1))`
bits. -/
theorem bits_msis_le {N d m q : ℕ} {β : ℝ} {a z} (h : (ModuleSIS N d m q β).IsSolution a z) :
    (∑ i, ∑ j, (1 + (z i j).natAbs.size) : ℕ) ≤ N * m * (2 + logb 2 (β + 1)) := by
  have pairs :=
    sum_bits_le (z := fun p : Fin m × Fin N => z p.1 p.2) (by simpa only [Fintype.sum_prod_type] using h.2.2)
  rwa [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    mul_comm (m : ℝ)] at pairs

/-- The machine writes the indices of a family beside its entries. -/
theorem leafCount_le_sum {α : Type} [Enc α] {m : ℕ} (f : Fin m → α) :
    leafCount f ≤ 3 * (m * m) + 1 + ∑ j, leafCount (f j) := by
  rw [leafCount_fun, Fin.sum_univ_def]
  exact Nat.add_le_add_right (leafCount_finRange_le m) _

/-- The machine takes at most two bits for each of these bits, and one more for each entry. -/
theorem leafCount_le_bits {m : ℕ} (z : Fin m → ℤ) :
    leafCount z ≤ 3 * (m * m) + 1 + (2 * ∑ j, (1 + (z j).natAbs.size) + m) := by
  have entry (j) : leafCount (z j) ≤ 2 * (1 + (z j).natAbs.size) + 1 := (leafCount_int_le_size _).trans (by omega)
  grw [leafCount_le_sum, Finset.sum_le_sum fun j _ => entry j, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem le_mul_size {k c bsq : ℕ} (h : k ≤ c * (2 + logb 2 (√bsq + 1))) : k ≤ c * (2 + bsq.size) := by
  have log_le : logb 2 (√bsq + 1) ≤ bsq.size := by
    rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_natCast]
    have root_le : √bsq ≤ bsq := sqrt_le_iff.2 ⟨bsq.cast_nonneg, mod_cast Nat.le_self_pow two_ne_zero bsq⟩
    grw [root_le]
    exact_mod_cast bsq.lt_size_self
  grw [log_le] at h
  exact_mod_cast h

section
variable {n m q bsq : ℕ} {δ : ℚ} {𝒪 : SisOrc n m q}

theorem leafCount_le_sisBd {A z} (h : (SIS n m q √bsq).IsSolution A z) : leafCount z ≤ sisBd m bsq := by
  have bits := le_mul_size (bits_sis_le h)
  grw [leafCount_le_bits, bits, sisBd]
  nlinarith

/-- Solutions are read in full. -/
theorem success_clip {S : Set (Fin m → ℤ)} (hS : ∀ z ∈ S, ∑ j, z j ^ 2 ≤ bsq) (𝒪 : SisOrc n m q) (ν) :
    (𝒪.clip fun _ => sisBd m bsq).success (SISIn n m q S) ν = 𝒪.success (SISIn n m q S) ν :=
  Search.Fits.success_clip (A := SISIn n m q S)
    (fun _ _ _ h => leafCount_le_sisBd ⟨sqrt_le_sqrt (mod_cast hS _ h.1), h.2⟩) 𝒪 fun _ _ => trivial

theorem success_clip_sis (𝒪 : SisOrc n m q) (ν) :
    (𝒪.clip fun _ => sisBd m bsq).success (SIS n m q √bsq) ν = 𝒪.success (SIS n m q √bsq) ν :=
  success_clip (fun _ hz => mod_cast (sqrt_le_sqrt_iff (Nat.cast_nonneg _)).1 hz) 𝒪 ν

theorem dist_sisText (a) : (sisText bsq a).Dist (idealLaws n 𝒪) (sisStep √bsq 𝒪 a) := (dist_consult _).map_step _

private theorem map_nonzeroInt {s : ℕ} (hs : 1 ≤ s) :
    (uniformBelow (2 * s)).map (nonzeroInt s) = PMF.uniformOnSet ((Finset.Icc (-s : ℤ) s).erase 0) := by
  rw [uniformBelow_eq_uniformOnSet (by omega)]
  refine PMF.map_uniformOnSet_of_bijOn ⟨0, by simpa⟩ ⟨fun c hc => ?_, fun c _ c' _ e => ?_, fun j hj => ?_⟩
  · grind [nonzeroInt]
  · grind [nonzeroInt]
  · exact ⟨(if j < 0 then j + s else j + s - 1).toNat, by grind, by grind [nonzeroInt]⟩

private theorem bezout (j : ℤ) : (j : ZMod q) * Int.gcdA j q = Int.gcd j q := by
  simpa using (congrArg (Int.cast : ℤ → ZMod q) (Int.gcd_eq_gcd_ab j q)).symm

private theorem smul_unitRoot (j : ℤ) (a : ZMod q) (w : ℕ) : j • unitRoot j a w = (Int.gcd j q : ℤ) • a := by
  obtain ⟨j', hj⟩ := Int.gcd_dvd_left j q
  have gcd_mul : (Int.gcd j q : ZMod q) * (q / Int.gcd j q : ℕ) = 0 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right j q)), ZMod.natCast_self]
  have j_eq : (j : ZMod q) = Int.gcd j q * j' := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hj
  simp only [unitRoot, zsmul_eq_mul, Nat.cast_mul, Int.cast_natCast]
  linear_combination a * bezout j + w * (q / Int.gcd j q : ℕ) * j_eq + w * j' * gcd_mul

variable [NeZero q]

private theorem injOn_unitRoot (j : ℤ) (a : ZMod q) : Set.InjOn (unitRoot j a) (Set.Iio (Int.gcd j q)) := by
  have dvd : Int.gcd j q ∣ q := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right j q)
  have pos : 0 < q / Int.gcd j q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) dvd) (gcd_pos j)
  have lt {w} (hw : w < Int.gcd j q) : w * (q / Int.gcd j q) < q :=
    (Nat.mul_lt_mul_of_pos_right hw pos).trans_eq (Nat.mul_div_cancel' dvd)
  intro w hw w' hw' e
  have mod_eq := (ZMod.natCast_eq_natCast_iff' ..).1 (add_left_cancel e)
  rw [Nat.mod_eq_of_lt (lt hw), Nat.mod_eq_of_lt (lt hw')] at mod_eq
  exact Nat.eq_of_mul_eq_mul_right pos mod_eq

/-- A uniform one among the `h^n` solutions of `j 𝛏 = h 𝐚`. -/
private theorem map_unitRoot (j : ℤ) (x : Fin n → ZMod q) :
    ((PMF.pi fun _ : Fin n => uniformBelow (Int.gcd j q)).map fun w i => unitRoot j (x i) (w i)) =
      PMF.uniformOnSet (Finset.univ.filter fun ξ => j • ξ = (Int.gcd j q : ℤ) • x) := by
  have ne : (Finset.range (Int.gcd j q)).Nonempty := ⟨0, Finset.mem_range.2 (gcd_pos j)⟩
  let indices : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => Finset.range (Int.gcd j q)
  have solves (w : Fin n → ℕ) : (j • fun i => unitRoot j (x i) (w i)) = (Int.gcd j q : ℤ) • x :=
    funext fun i => smul_unitRoot j (x i) (w i)
  have maps : Set.MapsTo (fun (w : Fin n → ℕ) i => unitRoot j (x i) (w i)) indices
      (Finset.univ.filter fun ξ => j • ξ = (Int.gcd j q : ℤ) • x) := fun w _ => by simpa using solves w
  have inj : Set.InjOn (fun (w : Fin n → ℕ) i => unitRoot j (x i) (w i)) indices := fun w hw w' hw' e =>
    funext fun i => injOn_unitRoot j (x i) (Finset.mem_range.1 (Fintype.mem_piFinset.1 hw i))
      (Finset.mem_range.1 (Fintype.mem_piFinset.1 hw' i)) (congrFun e i)
  rw [uniformBelow_eq_uniformOnSet (gcd_pos j), PMF.pi_uniformOnSet fun _ => ne]
  refine PMF.map_uniformOnSet_of_bijOn (Fintype.piFinset_nonempty.2 fun _ => ne)
    ⟨maps, inj, Finset.surjOn_of_injOn_of_card_le _ maps inj ?_⟩
  rw [← solves 0, card_fibre_smul]
  simp

theorem combText_sisText (bd) : CombText bd 1 0 (sisText (n := n) (m := m) (q := q) bsq) := by
  refine ⟨?_, 1, fun a => .consult _⟩
  rintro a _ ⟨o, -, out⟩ c hc
  obtain rfl := out_step.1 out
  have sol : (SIS n m q √bsq).IsSolution (sisMat a) c := by simpa using (Option.mem_filter_iff.1 hc).2
  exact ⟨norm_hat_one_pos sol.2.1, fun i => eval_int (congrFun sol.2.2 i)⟩

private theorem sure_unitQuery {bd} (a : Input n fun _ : Fin m => q) (p j) :
    (unitQuery bsq a p j).Sure (idealAns n bd) fun o => ∀ c ∈ o, 0 < ‖hat 1 c‖ ∧ ∀ i, ∃ z : ℤ, a.eval c i = z := by
  refine .step_bind <| .bind (P := ⊤) (fun _ _ => trivial) fun w _ =>
    .step_bind (.bind (P := ⊤) (fun _ _ => trivial) fun o _ => .step fun _ hc => ?_)
  obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 hc
  obtain ⟨sol, entry⟩ := @of_decide_eq_true _ (_) (Option.mem_filter_iff.1 hz).2
  refine ⟨norm_hat_one_pos fun e => ?_, fun i => eval_int ?_⟩
  · simpa [NeZero.ne q] using congrFun e p
  · exact sum_update_eq_zero (funext fun i => smul_unitRoot j (a p i) (w i)) sol entry i

theorem combText_unitText [NeZero m] (h : 1 ≤ bsq) (bd) :
    CombText bd 1 (n + 2) (unitText (n := n) (m := m) (q := q) bsq) := by
  have range_pos : 1 ≤ 2 * bsq.sqrt := by have := Nat.sqrt_pos.2 h; omega
  have query (a : Input n fun _ : Fin m => q) (p j) : DrawBound bd _ _ (unitQuery bsq a p j) :=
    .step_bind ((DrawBound.tab fun _ => .pick (gcd_pos _)).bind fun _ _ => .step_bind (DrawBound.consult _))
  have draws (a : Input n fun _ : Fin m => q) : DrawBound bd _ _ (unitText bsq a) :=
    (DrawBound.pick NeZero.one_le).bind fun p _ => (DrawBound.pick range_pos).bind fun c _ =>
      .step_bind (k := fun x : Fin m × ℤ => unitQuery bsq a x.1 x.2) (query ..)
  refine ⟨?_, _, fun a => (draws a).le (by omega) le_rfl⟩
  rintro a o ⟨p, -, c, -, x, -, out⟩
  exact sure_unitQuery a x.1 x.2 o out

theorem dist_unitText [NeZero m] (h : 1 ≤ bsq) (a) : (unitText bsq a).Dist (idealLaws n 𝒪) (unitStep √bsq 𝒪 a) := by
  have position : (uniformBelow m).map (Fin.ofNat m) = uniformLaw (Fin m) :=
    map_uniformBelow (NeZero.ne m) (by simp)
  have number := map_nonzeroInt (Nat.sqrt_pos.2 h)
  rw [← Real.floor_real_sqrt_eq_nat_sqrt] at number
  refine ((dist_pick _).bind fun p _ => (dist_pick _).bind fun c _ => .step_bind <| .step_bind
    ((Law.tab fun _ => dist_pick _).bind fun w _ => .step_bind ((dist_consult _).map_step _))).congr ?_
  same_draws [unitStep, unitKernel, ← position, ← number, ← map_unitRoot]

variable {ε : ℝ} {b P η s : ℚ} {B : List (QVec n)}

/-- P02 Proposition A.4 for Proposition 7.2; `β²` may be taken to be an integer (`SIS_eq_floor`). -/
theorem coinTrial_sisText (hn : CombNumbers n (fun _ : Fin m => q) 1 √bsq ε δ b P η 1)
    (h𝒪 : δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _)) (pair : TrialPair b B s) :
    CoinTrial (fun _ => sisBd m bsq) 𝒪 (combTrial 1 (sisText bsq) δ b η 1 0 (B, s)) ε b P (0.4 * δ)
      (trialBound cT n m δ (ups η 1 B s)) B s False := by
  have clipped := h𝒪.trans_eq (success_clip_sis 𝒪 _).symm
  exact hn.coinTrial pair (combText_sisText _).runs (fun a => sure_orcAns ((combText_sisText _).sure a)) dist_sisText
    (by simpa only [PMF.map_id] using (combines_sisStep clipped).scheme_sound (hn.numbers pair))
    fun _ hT => ⟨isStrong_strialWith clipped hn.toParams pair hT, False.elim⟩

/-- P02 Proposition A.4 for Lemma 8.5. -/
theorem coinTrial_unitText [NeZero m] {δ₀ : ℚ} (e : δ₀ = δ / (2 * m * bsq.sqrt))
    (hn : CombNumbers n (fun _ : Fin m => q) 1 √bsq ε δ₀ b P η 1)
    (h𝒪 : δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _)) (pair : TrialPair b B s) :
    CoinTrial (fun _ => sisBd m bsq) 𝒪 (combTrial 1 (unitText bsq) δ₀ b η 1 (n + 2) (B, s)) ε b P (0.4 * δ₀)
      (trialBound cT n m δ₀ (ups η 1 B s)) B s True := by
  replace e : (δ₀ : ℝ) = δ / (2 * m * ⌊√bsq⌋) := by simp [e, floor_real_sqrt_eq_nat_sqrt]
  have one_le : 1 ≤ bsq := mod_cast one_le_sqrt.1 hn.one_le_h
  have clipped := h𝒪.trans_eq (success_clip_sis 𝒪 _).symm
  exact hn.coinTrial pair (combText_unitText one_le _).runs
    (fun a => sure_orcAns ((combText_unitText one_le _).sure a)) (dist_unitText one_le)
    ((e ▸ combines_unitKernel hn.one_le_h clipped).scheme_sound (hn.numbers pair))
    fun _ hT => (isStrong_utrialWith clipped e hn.toParams pair hT).imp_right fun spread _ => spread

end

/-! ## Running times -/

variable {Γ : Ctx} {n m q bsq : Γ.ι → ℕ} {bd : Γ.ι → ℕ}

derive_poly unary sisBd

theorem bd_sisBd (hm : PolyU Γ m) (hb : Poly Γ bsq) : PBd Γ fun i => sisBd (m i) (bsq i) := (sisBd.polyU hm hb).bd

theorem readable_sis (hm : PolyU Γ m) (hb : Poly Γ bsq) :
    Readable Γ (I := fun i => SisInst (n i) (m i) (q i)) (fun i _ => Fin (m i) → ℤ) (fun i _ => sisBd (m i) (bsq i))
      fun _ _ => True := by poly [PolyDec.int, PolyDec.pi]

@[poly] theorem poly_sisMat {a : ∀ i, Input (n i) fun _ : Fin (m i) => q i} (hn : PolyU Γ n) (ha : Poly Γ a) :
    Poly Γ fun i => sisMat (a i) := Poly.transpose (A := fun i => of (a i)) (.fin hn) ha

@[poly] theorem poly_sisSol {A : ∀ i, SisInst (n i) (m i) (q i)} {z : ∀ i, Fin (m i) → ℤ} (hq : Poly Γ q)
    (hb : Poly Γ bsq) (hA : Poly Γ A) (hz : Poly Γ z) :
    Poly Γ fun i => (SIS (n i) (m i) (q i) √(bsq i)).IsSolution (A i) (z i) := by
  refine Poly.congr_iff (R := fun i => ∑ j, z i j ^ 2 ≤ bsq i ∧ z i ≠ 0 ∧ A i *ᵥ (fun j => (z i j : ZMod (q i))) = 0)
    (by poly) fun i => and_congr_left' ?_
  change _ ↔ √_ ≤ _
  rw [sqrt_le_sqrt_iff (Nat.cast_nonneg _)]
  norm_cast

variable {a : ∀ i, Input (n i) fun _ : Fin (m i) => q i}

theorem timed_sisText (hn : PolyU Γ n) (hq : Poly Γ q) (hb : Poly Γ bsq) (ha : Poly Γ a) (hbd : PBd Γ bd) :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i => sisText (bsq i) (a i) := by
  have inst := poly_sisMat hn ha
  refine (timed_consult inst hbd).bind (.step _ (.option_filter .var ?_))
  exact poly_sisSol hq.weaken⁺ hb.weaken⁺ inst.weaken⁺ .var

variable [∀ i, NeZero (q i)]

private theorem timed_unitQuery {p : ∀ i, Fin (m i)} {j : Γ.ι → ℤ} (hn : PolyU Γ n) (hq : Poly Γ q) (hb : Poly Γ bsq)
    (ha : Poly Γ a) (hbd : PBd Γ bd) (hp : Poly Γ p) (hj : Poly Γ j) :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i => unitQuery (bsq i) (a i) (p i) (j i) := by
  have hgcd : Poly Γ fun i => Int.gcd (j i) (q i) := by poly
  unfold unitQuery
  keep hgcd
  have bezout : Poly Γ fun i => Int.gcdA (j i) (q i) := by poly
  have matrix {P} : Poly (Γ.ext (fun i => Fin (n i) → ℕ) P) fun x => sisMat (Function.update (a x.1) (p x.1) fun k =>
      unitRoot (j x.1) (a x.1 (p x.1) k) (x.2.1 k)) := by poly [unitRoot]
  refine .bind (.tab (.fin hn) (timed_pick hgcd.weaken fun _ => gcd_pos _)) (.step_share matrix fun matrix =>
    (timed_consult matrix (by poly)).bind (.step _ (.option_map (.option_filter .var ?_) (by poly))))
  exact (poly_sisSol (by poly) (by poly) matrix.weaken⁺ .var).and' (by poly)

theorem timed_unitText [∀ i, NeZero (m i)] (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hb : Poly Γ bsq)
    (ha : Poly Γ a) (hbd : PBd Γ bd) (pos : ∀ i, 1 ≤ bsq i) :
    Brisk Γ (fun i => idealAns (n i) fun _ => bd i) fun i => unitText (bsq i) (a i) := by
  have range_pos i : 1 ≤ 2 * (bsq i).sqrt := by have := Nat.sqrt_pos.2 (pos i); omega
  exact (timed_pick hm.toPoly fun _ => NeZero.one_le).bind (by poly [timed_unitQuery, nonzeroInt])

end QL.P02
