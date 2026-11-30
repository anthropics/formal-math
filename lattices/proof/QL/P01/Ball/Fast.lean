/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Sieve.Group.Params
import QL.Quantum.Staged.Long.CTrial
import QL.Data.Height.Integer
public import QL.P01.Ball.Long
import QL.Quantum.Staged.Long.Held
import QL.Data.ZModule.Span

/-! # The circuits of Proposition 27.1, Corollary 27.2 and Theorem 26.1: sizes and outputs -/

public section

namespace QL.Ball

open QL.Regev QL.Decoder QL.Sieve QL.Network

section
variable {m β : ℕ} {ε τ Rsq : ℚ} {G X : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} (h : Input β Rsq G X t)
include h

/-- Proposition 27.1 (b): every output is a sorted subset of `𝓔_τ(t)`; with probability at least `1 - ε` it is this
set. -/
theorem Input.listing_list (slack : Slack β τ) (hε : 0 < ε) :
    Listing (listDecoderTrial G X t β ε τ Rsq) (errors G (1 - τ) t) ε :=
  listing_listTrial h.form h.data.short slack.pos slack.le hε fun _ hj =>
    have input := h.unitsInput slack hj
    ⟨fun _ => (units_spec.law input).executions, units_spec.summands input, units_spec.complete input⟩

/-- Proposition 27.1 (b): `𝓔_τ(t)` has at most `(m + 1) q` elements. -/
theorem Input.encard_errors_le (slack : Slack β τ) : (errors G (1 - τ) t).encard ≤ ((m + 1) * listDen m τ Rsq : ℕ) :=
  Ball.encard_errors_le h.form h.data.short slack.pos slack.le t

/-- Corollary 27.2, the output. -/
theorem Input.listing_one (hε : 0 < ε) : Listing (oneDecoderTrial G X t β ε Rsq) (errors G 1 t) ε :=
  listing_oneTrial h.form h.one_le
    (fun k => (h.shifts k).listing_list (slack_oneBits h.one_le h.le) (by positivity)) fun _ _ => length_of_listTrial

end

section
variable [Extra] [Extra.Had] {Q : QCtx} (hQ : Q.Fine) {m β : Q.par.ι → ℕ} {ε τ Rsq : Q.par.ι → ℚ} (hm : PolyU Q.par m)
  (hβ : PolyU Q.par β) (hε : Poly Q.par ε) (hτ : Poly Q.par τ) (hR : Poly Q.par Rsq)
  {G X : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ} (hG : Poly Q.all G)
  (hX : Poly Q.all X) (ht : Poly Q.all t) (h : ∀ j, Input (β (Q.π j)) (Rsq (Q.π j)) (G j) (X j) (t j))
include hQ hm hβ hε hR hG hX ht h

include hτ in
/-- Proposition 27.1 (a): the circuit is uniform, with parameters `m`, `β`, `ε`, `τ`, `R₁²`, of size at most
`q N(m + 1, R) poly(β)`; the output lies in `q poly(β)` places. -/
theorem rtrial_listDecoder (slack : ∀ j, Slack (β (Q.π j)) (τ (Q.π j))) :
    let n i := listDen (m i) (τ i) (Rsq i) * listWidth (m i) (ε i) (τ i) (Rsq i)
    let N i := listDen (m i) (τ i) (Rsq i) * parN (m i + 1) (listBound (τ i) (Rsq i))
    RTrial Q N N n (fun j => listDecoderTrial (G j) (X j) (t j) (β (Q.π j)) (ε (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)))
      fun j => inRow (n (Q.π j)) := by
  have hN := Poly.parN hm.un_succ (hτ.listBound hR)
  have some i : 0 < listDen (m i) (τ i) (Rsq i) := sqrtUp_pos _
  have pos i : 0 < parN (m i + 1) (listBound (τ i) (Rsq i)) := parN_pos (m i).succ_pos
  have lists := RTrial.listTrial hQ hm hβ hε hτ hR hG hX ht (h · |>.data) slack hN
    (units := fun j K J χ => executions K
      (unitsTrial (instBits (m (Q.π j)) (β (Q.π j))) (listBound (τ (Q.π j)) (Rsq (Q.π j))) J χ))
    (N := fun i => parN (m i + 1) (listBound (τ i) (Rsq i))) fun hK fine =>
      .executions (units_spec.size fine (r := fun p => m p.1 + 1) (β := fun p => instBits (m p.1) (β p.1))
        (R := fun p => listBound (τ p.1) (Rsq p.1)) hm.weaken.un_succ (hm.un_instBits hβ).weaken
        (hτ.listBound hR).weaken Poly.var.fst Poly.var.snd
        fun p => p.2.2 ▸ (h p.1.1).unitsInput (slack p.1.1) p.1.2.2) hK.weaken
  exact (lists.absorb (.const 2) fun i => by nlinarith [pos i]).absorbSpace
    ((hm.toPoly.listDen hτ hR).nat_mul hN) (.const 2) fun i => by nlinarith [pos i, some i]

/-- Corollary 27.2: the circuit is uniform, with parameters `m`, `β`, `ε`, `R₁²`, of size at most
`(2 m + 1) q N(m + 1, R) poly(β)`; the output lies in `q poly(β)` places. -/
theorem rtrial_oneDecoder :
    let n i := (2 * m i + 1) * oneWidth (m i) (ε i) (Rsq i)
    let N i := listDen (m i) (1 / (10 * m i)) (Rsq i) * parN (m i + 1) (listBound (1 / (10 * m i)) (Rsq i))
    RTrial Q (fun i => (2 * m i + 1) * N i) N n
      (fun j => oneDecoderTrial (G j) (X j) (t j) (β (Q.π j)) (ε (Q.π j)) (Rsq (Q.π j))) fun j => inRow (n (Q.π j)) :=
  have hτ := Poly.tenth hm
  .oneTrial hQ hm hβ hG ht (h · |>.data) ((hm.toPoly.listDen hτ hR).nat_mul (.parN hm.un_succ (hτ.listBound hR)))
    (poly_oneWidth hm hε hR) (rtrial_listDecoder (fine_targets hQ hm hβ (h · |>.data)) (m := fun p => m p.1)
      (β := fun p => oneBits (m p.1) (β p.1)) (ε := fun p => ε p.1 / (2 * m p.1 + 1)) (τ := fun p => 1 / (10 * m p.1))
      (Rsq := fun p => Rsq p.1) hm.weaken (hm.un_oneBits hβ).weaken (Poly.div_shifts hm hε).weaken hτ.weaken hR.weaken
      hG.weaken⁺ hX.weaken⁺ poly_targets (fun p => (h p.1.1).shifts _)
      fun p => slack_oneBits (h p.1.1).one_le (h p.1.1).le)

end

/-! ## Theorem 26.1 -/

section
variable {m β : ℕ} {ε : ℚ} {G X : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} (h : Given G X ε)
include h

/-- Theorem 26.1 (a): the output. -/
theorem Given.close_spec (bits : leafCount (G, X, t) ≤ β) : ∃ μ, (closeTrial G X t β ε).HasLaw μ ∧
    (∀ l ∈ μ.support, l.Nodup ∧ ∀ v ∈ l, v ∈ within G 1 t) ∧ 1 - (ε : ℝ) ≤ μ.prob {l | ∀ v, v ∈ l ↔ v ∈ within G 1 t} :=
  have ⟨_, law, lists⟩ := (h.input bits).listing_one h.eps_pos
  ⟨_, (law.map _).shown _, lists.toPoints⟩

/-- The points are few and short. -/
theorem Given.within_short (bits : leafCount (G, X, t) ≤ β) {l : List (Fin m → ℤ)} (nodup : l.Nodup)
    (close : ∀ v ∈ l, v ∈ within G 1 t) : l.length ≤ 1440 * m ^ 5 ∧ ∀ v ∈ l, ∀ k, |v k| ≤ 2 ^ (β + 1) := by
  have few := (Set.encard_le_encard (s := l.toFinset) fun v hv => close v (by simpa using hv)).trans
    (h.encard_within_le _)
  rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup nodup, Nat.cast_le] at few
  refine ⟨few, fun v hv k => ?_⟩
  change leafCount G + (leafCount X + leafCount t) ≤ β at bits
  have target : |t k| ≤ 2 ^ β := rat_abs_le_of_leafCount ((leafCount_apply_le t k).trans (by omega))
  have inverse : (ratM G)⁻¹ k k ≤ 2 ^ β :=
    (le_abs_self _).trans (((IntMatrix.ht_inv G).mono (show _ ≤ β by omega)).abs_le k k)
  have error : |v k - t k| ≤ 2 ^ β := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ 2 ^ β * 1 := coord_sq_le_mul h.form.map_intCast inverse ((close v hv).trans_eq (one_pow 2))
      _ ≤ 2 ^ β * 2 ^ β := by gcongr; exact one_le_pow₀ one_le_two
      _ = _ := (sq _).symm
  have point : |(v k : ℚ)| ≤ 2 ^ (β + 1) :=
    calc |(v k : ℚ)| = |v k - t k + t k| := by rw [sub_add_cancel]
      _ ≤ 2 ^ β + 2 ^ β := (abs_add_le ..).trans (add_le_add error target)
      _ = _ := by ring
  exact_mod_cast point

end

section
variable [Extra] [Extra.Had]
  {Q : QCtx} (hQ : Q.Fine) {m β : Q.par.ι → ℕ} {ε : Q.par.ι → ℚ} (hm : PolyU Q.par m) (hβ : PolyU Q.par β)
  (hε : Poly Q.par ε) {G X : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ}
  (hG : Poly Q.all G) (hX : Poly Q.all X) (ht : Poly Q.all t)
include hQ hm hβ hε hG hX ht

/-- Proof of Theorem 26.1: the circuit of Corollary 27.2 for `R₁ = 12 m` has size at most `N(m + 1, 147 m²) poly(β)`,
as `(2 m + 1) q` is polynomial; the output is gathered in one cell. -/
theorem ctrial_oneDecoder (h : ∀ j, Input (closeBits (β (Q.π j))) ((12 * m (Q.π j)) ^ 2) (G j) (X j) (t j)) :
    CTrial Q (fun i => parN (m i + 1) (147 * m i ^ 2)) (fun i => parN (m i + 1) (147 * m i ^ 2))
      fun j => oneDecoderTrial (G j) (X j) (t j) (closeBits (β (Q.π j))) (ε (Q.π j)) ((12 * m (Q.π j)) ^ 2) := by
  let q i := listDen (m i) (1 / (10 * m i)) ((12 * m i) ^ 2)
  let R i := listBound (1 / (10 * m i)) ((12 * m i) ^ 2)
  have radius_le i : R i ≤ 147 * m i ^ 2 := by
    rcases (m i).eq_zero_or_pos with zero | pos
    exacts [by simp [R, zero, listBound], (listBound_le pos).2]
  have copies_le i : parN (m i + 1) (R i) ≤ parN (m i + 1) (147 * m i ^ 2) + 1 :=
    (parN_mono _ (le_max_of_le_left (by positivity)) (radius_le i)).trans (Nat.le_succ _)
  have lattices_le i : q i ≤ 240 * m i ^ 3 + 1 := by
    rcases (m i).eq_zero_or_pos with zero | pos
    exacts [sqrtUp_le_iff.2 (by simp [zero]), (listDen_le pos).trans (Nat.le_succ _)]
  have rank := hm.toPoly.rat_natCast
  have hq : PBd Q.par fun i => 240 * m i ^ 3 + 1 := ((PBd.const 240).mul (hm.bd.pow 3)).add (.const 1)
  have lists := (rtrial_oneDecoder hQ hm hβ.un_closeBits hε (.twelve_sq hm) hG hX ht h).gather
    (pbd_onePlaces hm hε (.twelve_sq hm) (hq.of_le lattices_le)) (fun _ _ => length_of_oneTrial)
    fun _ => keepsPlaces_oneTrial
  have spaced := lists.absorbSpace (by poly [Poly.parN]) hq fun i => Nat.mul_le_mul (lattices_le i) (copies_le i)
  refine spaced.absorb (p := fun i => (2 * m i + 1) * (240 * m i ^ 3 + 1)) (by poly) fun i => ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (lattices_le i) (copies_le i))

/-- Theorem 26.1 (a): a uniform circuit of size at most `N(m + 1, 147 m²) poly(β)`. -/
theorem _root_.QL.CTrial.close (h : ∀ j, Given (G j) (X j) (ε (Q.π j)))
    (bits : ∀ j, leafCount (G j, X j, t j) ≤ β (Q.π j)) :
    CTrial Q (fun i => parN (m i + 1) (147 * m i ^ 2)) (fun i => parN (m i + 1) (147 * m i ^ 2))
      fun j => closeTrial (G j) (X j) (t j) (β (Q.π j)) (ε (Q.π j)) := by
  have circuit := ctrial_oneDecoder hQ hm hβ hε hG hX ht fun j => (h j).input (bits j)
  have rank := hQ.ok.pbd hm.bd
  have points := (Small.finPi rank (.int_abs_le_two_pow ((hQ.ok.pbd hβ.bd).add (.const 1)))).list
    ((PBd.const 1440).mul (rank.pow 5))
  refine circuit.compute ((Poly.toPoints ht.weaken .var).resize_small points.weaken ?_)
  rintro ⟨j, l, occurs⟩
  obtain ⟨_, law, lists⟩ := ((h j).input (bits j)).listing_one (h j).eps_pos
  obtain ⟨nodup, close⟩ := lists.toPoints.1 _ ((PMF.mem_support_map_iff ..).2 ⟨l, law.mem_support.2 occurs, rfl⟩)
  exact (h j).within_short (bits j) nodup close

end

end QL.Ball
