/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Solvable
public import QL.P01.Adjoint.Chains.Series
public import QL.P01.Sieve.Group.ClassState
import Mathlib.GroupTheory.Nilpotent
import QL.P01.Adjoint.Chains.Params
import QL.P01.Adjoint.Chains.ParamsTime
import QL.P01.Claims.Isometries
import QL.Num.Logs.Basic
import QL.Algebra.Negacyclic.Mod

/-! # Paper 1: [FIMSS14, Theorem 4.13] applied to the class states (Sections 1.4, 4, 31.1 and 31.6)

The cited theorem is neither proved nor assumed. Proved are its hypotheses for the groups and states of the paper, and
what its numbers of copies and of steps come to, whatever its unnamed constants. The circuits for its oracles and for
the generators of the series are those of Sections 2, 3 and 36; they are named in the docs and not stated again. -/

public section

namespace QL

open Matrix Real Ket Sieve F2

namespace FIMSS14

variable {G Y B : Type} [Group G] [Fintype Y] [DecidableEq Y] {ℓ len e s : ℕ}

theorem Costs.mono {c order : ℕ} {x x' : ℝ} (h : Costs c order ℓ e s len x) (le : x ≤ x') :
    Costs c order ℓ e s len x' :=
  fun ε pos le_one lg => (h ε pos le_one lg).imp (·.trans le) (·.trans le)

/-- A finite vector space over `𝔽₂` is elementary abelian or trivial. -/
private theorem Factor.of_equiv {A A' : Subgroup G} (le : A' ≤ A) [(A'.subgroupOf A).Normal] {Q : Type}
    [AddCommGroup Q] [Finite Q] (two : ∀ x : Q, 2 • x = 0) (φ : Multiplicative Q ≃* A ⧸ A'.subgroupOf A) :
    Factor A A' 2 1 := by
  let _ : Module (ZMod 2) Q := AddCommMonoid.zmodModule two
  let coordinates := (Module.finBasis (ZMod 2) Q).equivFun.toAddEquiv.symm.toMultiplicative.trans φ
  refine ⟨le, ‹_›, ?_⟩
  obtain zero | pos := (Module.finrank (ZMod 2) Q).eq_zero_or_pos
  · have : Subsingleton Q := Module.finrank_zero_iff.1 zero
    have : Subsingleton (A ⧸ A'.subgroupOf A) := φ.symm.injective.subsingleton
    exact .inr ⟨⟨⟨fun _ _ => Subsingleton.elim ..⟩⟩, Finite.card_le_one_iff_subsingleton.2 this⟩
  · exact .inl ⟨2, _, Nat.prime_two, le_rfl, pos, ⟨coordinates⟩⟩

/-- The orbit of a state that hides `H` consists of pairwise orthogonal states, and its stabilizer is `H`. -/
private theorem Applies.of_hides [Finite G] {Δ : Representation G Y} {Φ : Y → ℂ} {H : Subgroup G} {code : G → Fin ℓ → B}
    {S : ℕ → Subgroup G} (hides : Hides Δ H Φ) (two : IsPGroup 2 G) (binary : Nat.card B = 2)
    (unique : code.Injective) (top : S 0 = ⊤) (bot : S len = ⊥) (factor : ∀ i < len, Factor (S i) (S (i + 1)) e s) :
    Applies Δ Φ H code S len e s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := two.isNilpotent
  refine ⟨inferInstance, binary, unique, top, bot, factor, fun g => by simp [hides.braket_act],
    fun g g' ne => (hides_cosets hides g g').2 fun same => ne ((hides_cosets hides g g').1 same),
    fun g => ⟨fun fixed => by_contra fun out => ?_, hides.fixed⟩⟩
  simpa [fixed, braket_self, hides.nsq_eq] using hides.zero g out

/-- With `e = 2` and `s = 1` both numbers are bounded by a power of `ℓ + 3`. -/
private theorem costs_pow {order : ℕ} (short : order ≤ 2 ^ ℓ) (c : ℕ) :
    Costs c order ℓ 2 1 len ((ℓ + 3) ^ ((3 * c + 1) * (c + 1) * (len + 1))) := by
  intro ε pos le_one lg
  have lg_order : logb 2 order ≤ ℓ := by logs
  have lg_error : 0 ≤ logb 2 (1 / ε) := logb_nonneg one_lt_two (one_le_one_div pos le_one)
  set T := copies c order 2 1 len ε
  have copies_nonneg : 0 ≤ T := by unfold T copies; positivity
  have copies_le : T ≤ (ℓ + 3) ^ (3 * c * len) :=
    calc T = ((logb 2 order + 3) ^ (c * 2) * logb 2 (1 / ε)) ^ len := by simp [T, copies, add_assoc]; norm_num
      _ ≤ ((ℓ + 3) ^ (c * 2) * (ℓ + 2) ^ c) ^ len := by gcongr
      _ ≤ ((ℓ + 3) ^ (c * 2) * (ℓ + 3) ^ c) ^ len := by gcongr; norm_num
      _ = _ := by ring
  have one_le : (1 : ℝ) ≤ (ℓ + 3) ^ (3 * c * len) := one_le_pow₀ (by linarith)
  have both_le : max (2 * T) (ℓ * T + 2) ≤ (ℓ + 3) ^ ((3 * c + 1) * (len + 1)) :=
    calc _ ≤ (ℓ + 3 : ℝ) ^ (3 * c * len) * (ℓ + 3) := by refine max_le ?_ ?_ <;> nlinarith
      _ ≤ _ := by rw [← pow_succ]; gcongr <;> nlinarith
  exact ⟨by logs [(le_max_left ..).trans both_le], by logs [(le_max_right ..).trans both_le]⟩

end FIMSS14

open FIMSS14

/-! ## Part 1: the group `Γ` and the class state `Θ` (end of Sections 1.4 and 4) -/

namespace Sieve

open F2 Pair

variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

/-- PAPER. Section 1.4. The hypotheses of the theorem hold for `Γ = Γ_0 ⊇ ⋯ ⊇ Γ_k = {0}`, by Lemma 2.5 (c), and for
every state that hides `H`, as `Θ` does by Theorem 3.5. The oracles are the circuits for products and inverses and for
the action. -/
theorem applies_of_hides {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Δ : Representation (Gamma G k) Λ}
    {Θ : Λ → ℂ} (hides : Hides Δ (.closure (Gamma.signs G k)) Θ) :
    Applies Δ Θ (.closure (Gamma.signs G k)) Gamma.bits (fun i => .closure (Gamma.multiples G k i)) k 2 1 := by
  rw [show (fun i => Subgroup.closure (Gamma.multiples G k i)) = Gamma.layer G k from
    funext fun i => (Gamma.layer G k i).closure_eq]
  have order := card_gamma (G := G) (k := k)
  have : Finite (Gamma G k) := Nat.finite_of_card_ne_zero (order.trans_ne (by positivity))
  refine .of_hides hides (.of_card order) (by simp) Gamma.bits_injective Gamma.layer_zero
    Gamma.layer_self fun i hi => ?_
  obtain ⟨φ, -⟩ := exists_layer_equiv (G := G) hi
  exact .of_equiv (Gamma.layer_anti i.le_succ) (fun z => by ext; simp [two_smul, CharTwo.add_self_eq_zero]) φ

/-- PAPER. Section 1.4: for `κ = k + 1 = O(log(r R))` the numbers of copies and of steps are quasi-polynomial in `r
R`. -/
theorem costs_classState (b c : ℕ) : ∃ C : ℕ, ∀ (r k : ℕ) (G : Matrix (Fin r) (Fin r) ℤ) (R : ℝ), 1 ≤ r → 2 ≤ R →
    k + 1 ≤ b * logb 2 (r * R) →
    Costs c (Nat.card (Gamma G k)) (r * r * k) 2 1 k (2 ^ (C * logb 2 (r * R) ^ 2)) := by
  refine ⟨(b + 4) * ((3 * c + 1) * (c + 1) * b), fun r k G R hr hR hk => ?_⟩
  refine (costs_pow (card_gamma.trans_le (by rw [sq])) c).mono ?_
  have one_le : 1 ≤ logb 2 (r * R) := by logs
  have rank_le : r ≤ (2 : ℝ) ^ logb 2 (r * R) := by logs
  generalize logb 2 (r * R) = l at *
  have length_le : (k + 1 : ℝ) ≤ 2 ^ (b * l) := by logs
  have base_le : ((r * r * k : ℕ) + 3 : ℝ) ≤ 2 ^ ((b + 4) * l) := by logs [(r * r * k + 3 : ℝ) ≤ 4 * (r * r * (k + 1))]
  calc _ ≤ (2 ^ ((b + 4) * l) : ℝ) ^ ((3 * c + 1) * (c + 1) * (k + 1)) := by gcongr
    _ ≤ _ := by logs

end Sieve

/-! ## Part 5: the groups `Γ(𝔮)` and the class states (after Theorem 31.4; Section 31.6) -/

namespace Pair

open Adjoint
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι}

/-- PAPER. Section 31.6, hidden subgroups. The hypotheses of the theorem hold for the series of Proposition 35.3 (b),
strings of the length of Definition 35.4 and every state that hides the image of `O(L; 𝔮)`, as the class states of
`(L, L → L / 2^κ N)` do by 35.3 (c). The oracles are those of Step 3 of the proof of Theorem 36.3, and part 2 of its
circuit recovers the isometries. -/
theorem IsChain.applies {c : ℕ → Submodule ℤ (Matrix ι ι ℚ)} {j₀ κ D : ℕ} (hc : IsChain (rr L N Ω) c j₀)
    (hP : IsPair S N L) (hκ : 2 ≤ κ) {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ} (hx : Adapted (rr L N Ω) (c 0) x ε)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Δ : Representation (Gam L ((2 : ℤ) ^ κ • N) (c 0)) Λ} {Θ : Λ → ℂ}
    (hides : Hides Δ (Gam.image L _ S Ω (c 0)) Θ) :
    ∃ code : _ → V (κ * D - dimTwo (rr L N Ω) (c 0)),
      Applies Δ Θ (Gam.image L _ S Ω (c 0)) code (chainLayer L N Ω κ c j₀) (j₀ + κ - 1) 2 1 := by
  obtain ⟨finite, two_group, -, normal, top, bot, two, layer, -⟩ := hc.series hP hκ
  refine ⟨(hc.setup hP hκ).code hx rfl, .of_hides hides two_group (by simp) (Equiv.injective _) top bot fun j hj => ?_⟩
  obtain ⟨φ, -⟩ := layer j hj
  have := (Finite.of_injective _ φ.injective).of_equiv _ Multiplicative.toAdd
  refine .of_equiv (Setup.sub_mono (hc.extChain_anti j.le_succ)) ?_ φ
  rintro ⟨X⟩
  exact (Submodule.Quotient.mk_eq_zero _ (x := 2 • X)).2
    (two j (by simpa [two_smul] using Submodule.smul_mem_pointwise_smul X.1 (2 : ℤ) _ X.2))

/-- For the least `a²` with (Smoothing), the least `ν` with (Samples) is polynomial in `r` and `d`. -/
private theorem exists_samples {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) : ∃ aSq ν : ℕ, 0 < aSq ∧ d ≤ ν ∧
    64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq ∧ 8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν ∧
    ν ≤ 2 ^ 12 * (r * d) ^ 3 := by
  have rank : (1 : ℝ) ≤ r := mod_cast hr
  have one_le_d : (1 : ℝ) ≤ d := mod_cast hd
  set m : ℝ := r + 2 * d
  have m_le : m ≤ 3 * (r * d) := by unfold m; nlinarith
  have one_le_m : 1 ≤ m := by unfold m; linarith
  have log_pos : 0 < log (13 * r * √m) := by logs
  set aSq := ⌈64 / 15 * log (13 * r * √m) / π⌉₊
  have a_lt : π * aSq < 64 / 15 * log (13 * r * √m) + π := by
    rw [← lt_div_iff₀' pi_pos, add_div, div_self pi_pos.ne']
    exact Nat.ceil_lt_add_one (by positivity)
  have exp_le : exp (π * aSq / 32) ≤ 39 * r * m := by logs
  have one_le_exp : 1 ≤ exp (π * aSq / 32) := one_le_exp (by positivity)
  refine ⟨aSq, ⌈8 * d * m * exp (π * aSq / 32)⌉₊, Nat.ceil_pos.2 (by positivity), ?_,
    (div_le_iff₀' pi_pos).1 (Nat.le_ceil _), Nat.le_ceil _, Nat.ceil_le.2 ?_⟩
  · exact Nat.cast_le.1 (le_trans (by logs) (Nat.le_ceil _))
  · logs

/-- Any number `n` of class states is prepared by Theorem 34.3 with `ν` polynomial in `r` and `lg n`. -/
private theorem exists_accurate {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ d ν aSq, Accurate r n d ν aSq ∧ ν ≤ 2 ^ 31 * r ^ 6 * (Nat.clog 2 n + 1) ^ 3 := by
  have rank_le : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog one_lt_two r
  have count_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have lg_rank : Nat.clog 2 r ≤ r := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  set h := 29 + 4 * Nat.clog 2 r + 2 * Nat.clog 2 n with hh
  obtain ⟨aSq, ν, a_pos, d_le, width, number, ν_le⟩ := exists_samples hr (d := 2 * h) (by omega)
  refine ⟨2 * h, ν, aSq, ⟨by omega, a_pos, width, number, ?_, count_le.trans (by gcongr; omega)⟩, ?_⟩
  · have cube : (h : ℝ) ^ 3 ≤ 6 * exp h := by
      simpa [div_le_iff₀', Nat.factorial] using pow_div_factorial_le_exp (h : ℝ) h.cast_nonneg 3
    have powers : (2 ^ 29 * r ^ 4 * n ^ 2 : ℝ) ≤ exp h :=
      calc (2 ^ 29 * r ^ 4 * n ^ 2 : ℝ) ≤ 2 ^ 29 * (2 ^ Nat.clog 2 r) ^ 4 * (2 ^ Nat.clog 2 n) ^ 2 := by
            gcongr <;> assumption_mod_cast
        _ = 2 ^ h := by rw [hh]; ring
        _ ≤ exp 1 ^ h := by gcongr; linarith [add_one_le_exp 1]
        _ = _ := by rw [← exp_nat_mul, mul_one]
    rw [← sqrt_sq n.cast_nonneg, ← sqrt_mul (by positivity), sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    calc (n : ℝ) ^ 2 * (8 * r * ν * exp (-(2 * h : ℕ)))
        ≤ n ^ 2 * (8 * r * (2 ^ 12 * (r * (2 * h)) ^ 3) * exp (-(2 * h : ℕ))) := by gcongr; exact_mod_cast ν_le
      _ = 2 ^ 29 * r ^ 4 * n ^ 2 * h ^ 3 * exp (-(2 * h : ℕ)) / 2 ^ 11 := by ring
      _ ≤ exp h * (6 * exp h) * exp (-(2 * h : ℕ)) / 2 ^ 11 := by gcongr
      _ = 6 * exp (h + h + -(2 * h : ℕ)) / 2 ^ 11 := by rw [exp_add, exp_add]; ring
      _ ≤ _ := by
        push_cast
        ring_nf
        norm_num
  · calc ν ≤ 2 ^ 12 * (r * (2 * h)) ^ 3 := ν_le
      _ ≤ 2 ^ 12 * (r * (2 * (33 * (r * (Nat.clog 2 n + 1))))) ^ 3 := by gcongr; nlinarith
      _ = 2 ^ 12 * 66 ^ 3 * r ^ 6 * (Nat.clog 2 n + 1) ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num

/-- The total for `n = (w + 3)^(m len)` operations is a power of `z = (w + 3)^len β`. -/
private theorem steps_le {w len m r β ν a c : ℕ} {l X t : ℝ} (le : (w + 3 : ℝ) ^ l * β ^ 8 ≤ X ^ (a * t) * β ^ a)
    (length_le : len ≤ l) (hβ : 2 ≤ β) (r_le : r ≤ β) (hX : 0 ≤ X)
    (ν_le : ν ≤ 2 ^ 31 * r ^ 6 * (Nat.clog 2 ((w + 3) ^ (m * len)) + 1) ^ 3) :
    (((w + 3) ^ (m * len) : ℕ) * (β + ν + 2) ^ c : ℝ) ≤
      X ^ ((a * (m + (3 * m + 42) * c) : ℕ) * t) * β ^ (a * (m + (3 * m + 42) * c)) := by
  set n := (w + 3) ^ (m * len)
  set z := (w + 3) ^ len * β
  have β_le : β ≤ z := Nat.le_mul_of_pos_left β (by positivity)
  have n_le : n ≤ z ^ m := by logs [n, z]
  have one_le : 1 ≤ z ^ m := Nat.one_le_pow _ _ (by omega)
  have lg_le : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ν_le : ν ≤ z ^ (3 * m + 40) :=
    calc ν ≤ z ^ 31 * z ^ 6 * (z * z ^ m) ^ 3 := by grw [ν_le]; gcongr <;> nlinarith
      _ = _ := by ring
  have sum_le : β + ν + 2 ≤ z ^ (3 * m + 42) := by
    have : z ≤ z ^ (3 * m + 40) := Nat.le_self_pow (by omega) z
    calc β + ν + 2 ≤ 2 * 2 * z ^ (3 * m + 40) := by omega
      _ ≤ z * z * z ^ (3 * m + 40) := by gcongr <;> omega
      _ = _ := by ring
  have z_le : (z : ℝ) ≤ X ^ (a * t) * β ^ a := le_trans (by logs [z]) le
  calc (n * (β + ν + 2) ^ c : ℝ) ≤ z ^ m * (z ^ (3 * m + 42)) ^ c := by gcongr <;> assumption_mod_cast
    _ = z ^ (m + (3 * m + 42) * c) := by ring
    _ ≤ (X ^ (a * t) * β ^ a) ^ (m + (3 * m + 42) * c) := by gcongr
    _ = _ := by
      rw [mul_pow, ← rpow_mul_natCast hX, ← pow_mul]
      push_cast
      ring_nf

/-- PAPER. After Definition 35.2, for Theorem 31.4: an admissible chain begins with `𝔮` and has length at most `⌈lg f⌉`;
the proof takes the chain of powers of `𝔮`. -/
theorem IsNil.exists_chain {q : Submodule ℤ (Matrix ι ι ℚ)} {f : ℕ} (nil : IsNil (rr L N Ω) q f) (hP : IsPair S N L) :
    ∃ c j₀, IsChain (rr L N Ω) c j₀ ∧ c 0 = q ∧ j₀ ≤ Nat.clog 2 f :=
  ⟨_, _, nil.isChain (rr_mul_rr hP.le), nil.powChain_zero, Nat.clog_mono_right 2 nil.nilIndex.2⟩

/-- PAPER. Section 31.1, after Theorem 31.4, and Section 31.6. The bound `(r lg(2Rf))^O(lg(2Rf)) β^O(1)` for Theorem
31.4, and with `f = 1` (so `j₀ = 0`, `𝔮 = 2𝔯`) for Theorem 31.2 (a). For the `κ` of Table 36.1 a number `n` bounds the
copies and the operations, each of which is charged `poly(β, ν)` steps, as in Theorems 34.3 and 36.3. This is one
execution with a constant error; `O(lg(1/ε))` executions cost a factor `O(β)`. Only the numbers are stated: the series
of length `j₀ + κ - 1` is that of `Proposition_35_3_automorphisms`. -/
theorem IsChain.costs (c : ℕ) : ∃ C : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ}
    {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {q : ℕ → Submodule ℤ (Matrix ι ι ℚ)} {j₀ f D β : ℕ}
    {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ} {Rsq : ℚ}, IsPair S N L → IsChain (rr L N Ω) q j₀ →
    Adapted (rr L N Ω) (q 0) x ε → 1 ≤ f → j₀ ≤ Nat.clog 2 f → 1 ≤ Rsq → 2 ≤ β →
    let r := Fintype.card ι
    let κ := kap Rsq
    let lg := logb 2 (2 * (√Rsq * f))
    r ≤ β → ∃ n d ν aSq : ℕ,
      Costs c (Nat.card (Gam L ((2 : ℤ) ^ κ • N) (q 0))) (κ * D - dimTwo (rr L N Ω) (q 0)) 2 1 (j₀ + κ - 1) n ∧
      Accurate r n d ν aSq ∧ (n * (β + ν + 2) ^ c : ℝ) ≤ (r * lg) ^ (C * lg) * β ^ C := by
  let m := (3 * c + 1) * (c + 1)
  refine ⟨(4 + 2) * (8 + 1) * (m + (3 * m + 42) * c),
    fun {ι} _ _ S L N Ω q j₀ f D β x ε Rsq hP chain hx hf hj hR hβ => ?_⟩
  intro r κ lg r_le
  have hr : 1 ≤ r := Fintype.card_pos_iff.2 hP.pos
  have seven_le : 7 ≤ κ := seven_le_kap
  set ℓ := κ * D - dimTwo (rr L N Ω) (q 0)
  have order : Nat.card (Gam L ((2 : ℤ) ^ κ • N) (q 0)) = 2 ^ ℓ := by
    simp [Nat.card_congr ((chain.setup hP (κ := κ) (by omega)).code hx rfl), ℓ]
  obtain ⟨d, ν, aSq, accurate, ν_le⟩ := exists_accurate hr ((ℓ + 3) ^ (m * (j₀ + κ - 1 + 1)))
  refine ⟨_, d, ν, aSq, (costs_pow order.le c).mono (by norm_cast), accurate, ?_⟩
  have one_le_f : (1 : ℝ) ≤ f := mod_cast hf
  have one_le_R := one_le_sqrt_R hR
  have lg_mul : logb 2 (√Rsq * f) = logb 2 √Rsq + logb 2 f := logb_mul (by positivity) (by positivity)
  have lg_eq : lg = 1 + logb 2 (√Rsq * f) := by rw [← logb_self_eq_one one_lt_two, ← logb_mul] <;> positivity
  have lg_f : 0 ≤ logb 2 f := logb_nonneg one_lt_two one_le_f
  have lg_R : 0 ≤ logb 2 √Rsq := logb_nonneg one_lt_two one_le_R
  have one_le_lg : 1 ≤ lg := by linarith
  have κ_le : κ ≤ logb 2 √Rsq + 7 := kap_le_logb hR
  have length_le : (j₀ + κ - 1 + 1 : ℕ) ≤ logb 2 (√Rsq * f) + (8 : ℕ) := by
    have j_le : (j₀ : ℝ) ≤ logb 2 f + 1 := by num
    rw [Nat.sub_add_cancel (by omega)]
    push_cast
    linarith
  have base_le : (ℓ + 3 : ℝ) ≤ 2 ^ 4 * (r * lg) ^ 2 := by
    have rank : D ≤ r ^ 2 := hx.finrank_eq ▸ hP.finrank_rr.2
    calc (ℓ + 3 : ℝ) ≤ κ * r ^ 2 + 3 := by gcongr; exact_mod_cast (Nat.sub_le ..).trans (Nat.mul_le_mul_left κ rank)
      _ ≤ 7 * lg * r ^ 2 + 9 * 1 ^ 2 * 1 := by gcongr <;> linarith
      _ ≤ 7 * lg * r ^ 2 + 9 * r ^ 2 * lg := by gcongr; exact_mod_cast hr
      _ = 2 ^ 4 * r ^ 2 * lg ^ 1 := by ring
      _ ≤ 2 ^ 4 * r ^ 2 * lg ^ 2 := by gcongr; norm_num
      _ = _ := by ring
  exact steps_le (Iso.rpow_le_quasi hr hβ (one_le_mul_of_one_le_of_one_le one_le_R one_le_f) (by positivity) base_le)
    length_le hβ r_le (by positivity) ν_le

end Pair

end QL
