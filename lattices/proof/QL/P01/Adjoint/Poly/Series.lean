/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Format
public import QL.P01.Adjoint.Chains.Series
public import QL.P01.Adjoint.Poly.Adapted
public import QL.P01.Stab.Conversion.Blocks
import QL.P01.Adjoint.Poly.Params
import QL.P01.Data.Input.Entries
import QL.P01.Adjoint.Chains.Params
import QL.Data.ZModule.Subgroup

/-! # The series associated with an admissible chain is computable (Step 3 of the proof of Theorem 36.3) -/

public section

namespace QL.Pair

open Adjoint
open scoped Pointwise

section Heights
variable {ι : Type} {m D : ℕ}

private theorem ht_geom [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℚ} (h : Ht m X) (c : ℕ) :
    Ht (c + c * (m + Fintype.card ι) + 1) (∑ i ∈ Finset.range c, (-X) ^ i - 1) := by
  have neg {n} {A : Matrix ι ι ℚ} (h : Ht n A) : Ht n (-A) := h.neg
  refine sub_eq_add_neg (∑ i ∈ Finset.range c, (-X) ^ i) 1 ▸ Ht.add (m' := 0) ?_ (neg .one)
  refine (((neg h).matrix_prod (μ := ι) c).sum c).ht fun j k => ⟨(List.range c).map fun i => ((-X) ^ i) j k,
    by simpa using Nat.lt_two_pow_self.le, List.forall_mem_map.2 fun i hi => ?_, Matrix.sum_apply ..⟩
  refine ⟨.replicate i (-X), by simpa using (List.mem_range.1 hi).le, fun B hB a b => ⟨a, b, ?_⟩, j, k, by simp⟩
  rw [List.eq_of_mem_replicate hB]

variable {x : Fin D → Matrix ι ι ℚ} {Y : ℕ → ℕ → Matrix ι ι ℚ} {j₀ a κ k : ℕ} (hx : Ht m (flat x))
  (hY : a < j₀ → Ht m (flat fun t : Fin D => Y a t)) (le : k ≤ D) (ha : a - j₀ + 1 ≤ κ)
include hx hY le ha

private theorem ht_chainGen : Ht (κ + m) (flat fun t : Fin k => chainGen x Y j₀ a t) := by
  unfold chainGen
  split
  · exact Ht.mono ((hY ‹_›).sub fun t p => ⟨t.castLE le, p, rfl⟩) (Nat.le_add_left ..)
  · refine ((HtOn.natCast (Nat.pow_le_pow_right two_pos ha)).mul hx).ht fun t p =>
      ⟨_, _, ⟨_, le_rfl, rfl⟩, ⟨t.castLE le, p, rfl⟩, ?_⟩
    simp [flat, t.2.trans_le le]
    rfl

private theorem ht_chainSum [Enumeration ι] (z : F2.V k) : Ht (κ + m + D) (chainSum x Y j₀ a z) := by
  refine ((htOn_latPoint (n := 0) (ht_chainGen hx hY le ha)).ht fun j l =>
    ⟨fun t => (z t).val, fun t => ?_, j, l, ?_⟩).mono (by omega)
  · have := (z t).val_lt
    rw [Nat.abs_cast]
    omega
  · simp only [chainSum, latticePoint_apply, natCast_zsmul]

end Heights

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ j, Fintype (ι j)] [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)]
  [∀ j, Enc.Injective (ι j)] {D c j₀ a k κ m : Γ.ι → ℕ} {X X' : ∀ j, Matrix (ι j) (ι j) ℚ}
  (h0 : Poly Γ fun j => (0 : Matrix (ι j) (ι j) ℚ))
include h0

private theorem poly_circ (hX : Poly Γ X) (hX' : Poly Γ X') (low : Low Γ X) (low' : Low Γ X') :
    (Poly Γ fun j => X j + X' j + X j * X' j) ∧ Low Γ fun j => X j + X' j + X j * X' j := by
  have result := (low.add low').add (low.mul low' h0.enum_of_matrix.card_bd)
  refine ⟨result.sized (.const 1) h0.format ?_, result⟩
  poly

private theorem poly_geom [∀ j, DecidableEq (ι j)] (hX : Poly Γ X) (low : Low Γ X) (hc : PolyU Γ c) :
    (Poly Γ fun j => ∑ i ∈ Finset.range (c j), (-X j) ^ i - 1) ∧
      Low Γ fun j => ∑ i ∈ Finset.range (c j), (-X j) ^ i - 1 := by
  obtain ⟨m, hm, ht⟩ := low
  have card := h0.enum_of_matrix.card_bd
  have result : Low Γ fun j => ∑ i ∈ Finset.range (c j), (-X j) ^ i - 1 := ⟨_, by poly, fun j => ht_geom (ht j) (c j)⟩
  refine ⟨result.sized (.const 1) h0.format ?_, result⟩
  poly

omit [∀ j, Fintype (ι j)] in
private theorem poly_chainSum {x : ∀ j, Fin (D j) → Matrix (ι j) (ι j) ℚ} {Y : ∀ j, ℕ → ℕ → Matrix (ι j) (ι j) ℚ}
    {z : ∀ j, F2.V (k j)} (hx : Poly Γ x) (hj : PolyU Γ j₀) (ha : PolyU Γ a) (hk : PolyU Γ k) (hz : Poly Γ z)
    (le : ∀ j, k j ≤ D j)
    (hY : Poly (Γ.ext (fun _ => UnaryNumber) fun j t => a j < j₀ j ∧ t.n < D j) fun p => Y p.1 (a p.1) p.2.1.n)
    (hD : PBd Γ D) (hκ : PBd Γ κ) (hm : PBd Γ m) (htx : ∀ j, Ht (m j) (flat (x j)))
    (htY : ∀ j, a j < j₀ j → Ht (m j) (flat fun t : Fin (D j) => Y j (a j) t)) (bd : ∀ j, a j - j₀ j + 1 ≤ κ j) :
    (Poly Γ fun j => chainSum (x j) (Y j) (j₀ j) (a j) (z j)) ∧
      Low Γ fun j => chainSum (x j) (Y j) (j₀ j) (a j) (z j) := by
  have h2 : Poly (Γ.all fun j => Fin (k j)) fun p =>
      (2 : ℤ) ^ (a p.1 - j₀ p.1 + 1) • (List.ofFn (x p.1)).getD p.2.1 0 :=
    (hx.ofFn_fun.weaken.list_getD Poly.var.fin_val h0.weaken).matrix_smul
      ((((Poly.const 2).int_pow (ha.un_sub hj).un_succ).rat_intCast.weaken.weaken.rat_mul .var).congr
        fun _ => (zsmul_eq_mul ..).symm)
  have ht : PolyU (Γ.all fun j => Fin (k j)) fun p => p.2.1 := Poly.un_fin_val .var hk.bd.weaken
  have h1 : Poly ((Γ.all fun j => Fin (k j)).sub fun p => a p.1 < j₀ p.1) fun p => Y p.1.1 (a p.1.1) p.1.2.1 :=
    hY.feed (f := fun j (t : UnaryNumber) => Y j (a j) t.n) Ctx.Le.refl.ext⁺ ht.weakenSub
      fun p => ⟨p.2, p.1.2.1.2.trans_le (le _)⟩
  have generator : Poly (Γ.all fun j => Fin (k j)) fun p => chainGen (x p.1) (Y p.1) (j₀ p.1) (a p.1) p.2.1 :=
    Low.sized ⟨_, (hκ.add hm).weaken, fun p => (ht_chainGen (htx _) (htY _) (le _) (bd _)).sub
      fun j l => ⟨p.2.1, (j, l), rfl⟩⟩ (.const 1) h0.weaken.format
        (.ite (ha.toPoly.nat_lt hj.toPoly).weaken h1 h2.weakenSub)
  have h3 : Poly Γ fun j t => ((z j t).val : ℤ) := by poly
  have low : Low Γ fun j => chainSum (x j) (Y j) (j₀ j) (a j) (z j) :=
    ⟨_, (hκ.add hm).add hD, fun j => ht_chainSum (htx j) (htY j) (le j) (bd j) _⟩
  refine ⟨low.sized (.const 1) h0.format ?_, low⟩
  exact (h0.latPoint_fin (g := fun j t => chainGen (x j) (Y j) (j₀ j) (a j) t)
    (.lam (.fin hk) generator) h3).congr fun j =>
      (latticePoint_apply ..).trans (Finset.sum_congr rfl fun _ _ => natCast_zsmul ..)

omit [∀ j, Fintype (ι j)] in
/-- The element that a string stands for, with its height. -/
theorem poly_ofBits {r q : ∀ j, Submodule ℤ (Matrix (ι j) (ι j) ℚ)} {n : Γ.ι → ℕ}
    {x : ∀ j, Fin (D j) → Matrix (ι j) (ι j) ℚ} {ε : ∀ j, Fin (D j) → ℕ} {b : ∀ j, F2.V (n j)} (hκ : PolyU Γ κ)
    (hD : PBd Γ D) (hx : Poly Γ x) (hε : Poly Γ ε) (hb : Poly Γ b) (low : Low Γ fun j => flat (x j))
    (adapted : ∀ j, Adapted (r j) (q j) (x j) (ε j)) (pos : ∀ j, 1 ≤ κ j)
    (len : ∀ j, n j = κ j * D j - dimTwo (r j) (q j)) :
    (Poly Γ fun j => ofBits (κ j) (x j) (ε j) (b j)) ∧ Low Γ fun j => ofBits (κ j) (x j) (ε j) (b j) := by
  obtain ⟨m, hm, ht⟩ := low
  have low : Low Γ fun j => ofBits (κ j) (x j) (ε j) (b j) :=
    ⟨_, (hκ.bd.add hm).add hD, fun j => (adapted j).ht_ofBits (pos j) (len j) (ht j) _⟩
  exact ⟨low.resize (.const 1) h0.enum_of_matrix h0.enum_of_matrix (.ofBits h0 hκ hx hε hb) (.cells h0), low⟩

end

variable {Q : QCtx} {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Enumeration (ι j)]
  [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)] {S : ∀ j, Matrix (ι j) (ι j) ℚ} {L N : ∀ j, Submodule ℤ (ι j → ℚ)}
  {Ω : ∀ j, EndStr (ι j)} {κ D n : Q.par.ι → ℕ} {x : ∀ j, Fin (D (Q.π j)) → Matrix (ι j) (ι j) ℚ}
  {ε : ∀ j, Fin (D (Q.π j)) → ℕ}

/-- Products and inverses in `Γ(𝔮)` are computed on the strings. -/
theorem coded_code {q : ∀ j, Submodule ℤ (Matrix (ι j) (ι j) ℚ)}
    (h : ∀ j, Setup (S j) (L j) (N j) (Ω j) (q j) (κ (Q.π j)))
    (adapted : ∀ j, Adapted (rr (L j) (N j) (Ω j)) (q j) (x j) (ε j))
    (len : ∀ j, n (Q.π j) = κ (Q.π j) * D (Q.π j) - dimTwo (rr (L j) (N j) (Ω j)) (q j)) (hQ : Q.Ok)
    (h0 : Poly Q.all fun j => (0 : Matrix (ι j) (ι j) ℚ)) (hκ : PolyU Q.par κ) (hD : PolyU Q.par D)
    (hn : PolyU Q.par n) (hx : Poly Q.all x) (hε : Poly Q.all ε) (low : Low Q.all fun j => flat (x j)) :
    Stab.Coded Q fun j => (h j).code (adapted j) (len j) := by
  have element {A : Q.all.ι → Type} [∀ j, Enc (A j)] {b : ∀ p : (Q.on A).ι, F2.V (n (Q.π p.1))} (hb : Poly _ b) :=
    poly_ofBits h0.weaken (hQ.poly hκ).weaken (hQ.pbd hD.bd).weaken hx.weaken hε.weaken hb (low.le Ctx.Le.refl.ext)
      (fun _ => adapted _) (fun p => le_of_lt (h p.1).two_le) fun _ => len _
  have string {A : Q.all.ι → Type} [∀ j, Enc (A j)] {X : ∀ p : (Q.on A).ι, Matrix (ι p.1) (ι p.1) ℚ}
      (hX : Poly _ X ∧ Low _ X) := Poly.toBits h0.weaken (hQ.poly hκ).weaken (hQ.poly hD).weaken hx.weaken hε.weaken
    (low.le Ctx.Le.refl.ext) (hQ.poly hn).weaken hX
  refine .of hQ hn ?_ ?_
  · simp only [Setup.code_mul]
    obtain ⟨left, low_left⟩ := element (A := fun j => F2.V (n (Q.π j)) × F2.V (n (Q.π j))) Poly.var.fst
    obtain ⟨right, low_right⟩ := element (A := fun j => F2.V (n (Q.π j)) × F2.V (n (Q.π j))) Poly.var.snd
    poly [poly_circ]
  · simp only [Setup.code_inv]
    obtain ⟨given, low_given⟩ := element (A := fun j => F2.V (n (Q.π j))) .var
    exact string (poly_geom h0.weaken given low_given (by poly))

theorem computable_chain {μ : Q.par.ι → List ℕ} {c : ∀ j, ℕ → Submodule ℤ (Matrix (ι j) (ι j) ℚ)}
    {Y : ∀ j, ℕ → ℕ → Matrix (ι j) (ι j) ℚ} (h : ∀ j, Setup (S j) (L j) (N j) (Ω j) (c j 0) (κ (Q.π j)))
    (chain : ∀ j, IsChain (rr (L j) (N j) (Ω j)) (c j) (μ (Q.π j)).length) (gen : ∀ j, IsGens (c j) (μ (Q.π j)) (Y j))
    (adapted : ∀ j, Adapted (rr (L j) (N j) (Ω j)) (c j 0) (x j) (ε j))
    (len : ∀ j, n (Q.π j) = κ (Q.π j) * D (Q.π j) - dimTwo (rr (L j) (N j) (Ω j)) (c j 0)) (hQ : Q.Ok)
    (h0 : Poly Q.all fun j => (0 : Matrix (ι j) (ι j) ℚ)) (hκ : PolyU Q.par κ) (hD : PolyU Q.par D)
    (hn : PolyU Q.par n) (hx : Poly Q.all x) (hε : Poly Q.all ε) (hμ : Poly Q.par μ) (le : ∀ i, ∀ m ∈ μ i, m ≤ D i)
    (hY : Poly (Q.all.ext (fun _ => UnaryNumber × UnaryNumber) fun j p => p.1.n < (μ (Q.π j)).length ∧
      p.2.n < D (Q.π j))
      fun p => Y p.1 p.2.1.1.n p.2.1.2.n) {m : Q.all.ι → ℕ} (hm : PBd Q.all m) (htx : ∀ j, Ht (m j) (flat (x j)))
    (htY : ∀ j, ∀ a < (μ (Q.π j)).length, Ht (m j) (flat fun t : Fin (D (Q.π j)) => Y j a t)) :
    Stab.Computable Q (fun j => (h j).code (adapted j) (len j)) (fun i => (μ i).length + κ i - 1)
      (μ := fun i => gens (D i) (μ i)) fun j => chainPhi (L j) _ (c j 0) (x j) (Y j) (μ (Q.π j)) := by
  have hg : PolyU (Q.round fun i => (μ i).length + κ i - 1).par fun p => gens (D p.1) (μ p.1) p.2.1.n :=
    Poly.un_gens hD.weaken hμ.weaken (fun p => le p.1) (PolyU.toPoly .var)
  have phi j l z : (h j).code (adapted j) (len j) (chainPhi (L j) _ (c j 0) (x j) (Y j) (μ (Q.π j)) l z) = _ :=
    (h j).code_of _ _ ((chain j).extChain_le _ ((chain j).chainSum_mem (adapted j) (gen j) l z))
  refine ⟨coded_code h adapted len hQ h0 hκ hD hn hx hε ⟨m, hm, htx⟩, by poly, hg, ?_⟩
  simp only [phi]
  refine .toBits h0.weaken⁺ (hQ.poly hκ).weaken⁺ (hQ.poly hD).weaken⁺ hx.weaken⁺
    hε.weaken.weaken ⟨_, hm.weaken.weaken, fun _ => htx _⟩ (hQ.poly hn).weaken.weaken (poly_chainSum h0.weaken.weaken
      hx.weaken.weaken (hQ.poly hμ.un_length).weaken.weaken Poly.var.weaken ((hQ.round _).poly hg).weaken .var
      (fun p => gens_le_of (le _) _) ?_ (hQ.pbd hD.bd).weaken.weaken (hQ.pbd hκ.bd).weaken.weaken hm.weaken.weaken
      (fun _ => htx _) (fun _ => htY _ _) fun p => ?_)
  · poly
  · have : p.1.2.1.n < (μ (Q.π p.1.1)).length + κ (Q.π p.1.1) - 1 := p.1.2.2
    have := (h p.1.1).two_le
    omega

end QL.Pair
