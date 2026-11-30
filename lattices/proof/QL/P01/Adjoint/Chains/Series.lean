/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Chains.Gamma
public import QL.P01.Adjoint.Chains.Adapted
import QL.P01.Adjoint.Chains.Params
public import QL.P01.Pair.Class
public import QL.P01.Sieve.Group.Gamma
import QL.P01.Pair.Integral
import QL.P01.Stab.Conversion.Layer

/-! # Class states hide the image of `O(L; 𝔮)`; the series associated with an admissible chain (35.3 (c), 35.4) -/

public section

namespace QL.Pair

open Matrix Adjoint
open Sieve (Hides permRep)
open F2 (V)
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {q : Submodule ℤ (Matrix ι ι ℚ)} {κ D n : ℕ}
  {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ}

omit [DecidableEq ι] in
/-- PAPER. Proposition 35.3 (b): `Γ(𝔮)` is a group of automorphisms of `L/M`. -/
theorem Gam.toAut_injective {M : Submodule ℤ (ι → ℚ)} : Function.Injective (Gam.toAut L M q) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ _).injective.comp Subtype.val_injective

namespace Setup

variable (h : Setup S L N Ω q κ)
include h

local notation "M" => (2 : ℤ) ^ κ • N

/-- `covers` for the sums of vectors `v t` whose classes span `𝔞 / 𝔞'`, if `2𝔞 ⊆ 𝔞'`. -/
theorem isLayer {a a' : Submodule ℤ (Matrix ι ι ℚ)} (I : Adjoint.IsIdeal q a) (I' : Adjoint.IsIdeal q a')
    (normal : (Gam.sub L M q a).Normal) (sq : a * a ≤ a') (two : (2 : ℤ) • a ≤ a') {m : ℕ} {v : Fin m → Matrix ι ι ℚ}
    (span : Submodule.span ℤ (Set.range v) ⊔ a' = a) :
    Stab.IsLayer (Gam.sub L M q a) (Gam.sub L M q a') fun z : V m => Gam.of L M q (∑ t, (z t).val • v t) := by
  have hv t : v t ∈ a := span.le (Submodule.mem_sup_left (Submodule.subset_span ⟨t, rfl⟩))
  have even {n : ℤ} (hn : (n : ZMod 2) = 0) (t) : n • v t ∈ a' := by
    obtain ⟨n, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1 hn
    exact two ⟨n • v t, a.smul_mem _ (hv t), (mul_smul ..).symm⟩
  refine (h.covers I I' (le_sup_right.trans span.le) sq (fun z => a.sum_mem fun t _ => nsmul_mem (hv t) _)
    (fun z z' => ?_) fun X hX => ?_).isLayer normal
  · rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine a'.sum_mem fun t _ => ?_
    simpa only [_root_.sub_smul, add_smul, natCast_zsmul] using
      even (n := (z t).val + (z' t).val - ((z + z') t).val) (by simp) t
  · obtain ⟨_, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (span.ge hX)
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hu
    refine ⟨fun t => n t, ?_⟩
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine add_mem (a'.sum_mem fun t _ => ?_) hw
    simpa only [_root_.sub_smul, natCast_zsmul] using even (n := n t - (n t : ZMod 2).val) (by simp) t

theorem level_le : M ≤ (4 : ℤ) • L := (pow_smul_anti h.two_le).trans (smul_mono_right (4 : ℤ) h.pair.le)

private theorem kernel_eq : kernel (quot L M) = M :=
  kernel_quot (h.level_le.trans (Submodule.smul_le_self_of_tower ..))

/-- `L → L/2^κ N` is a level structure to which Theorem 33.7 applies. -/
theorem isLevel : IsLevel (quot L M) ∧ kernel (quot L M) ≤ (4 : ℤ) • L :=
  have := h.pair.latL
  have := h.latM
  ⟨isLevel_quot, h.kernel_eq.trans_le h.level_le⟩

/-- `barHom` is the map `h ↦ h̄` of Theorem 33.7 (c). -/
theorem induces_barHom (g) : Induces (quot L M) g.1.1 (Gam.toAut L M q (h.barHom g)) :=
  fun y y' e => (h.of_smul_mk g.2.2 y y' (by simp [e, sub_mulVec])).symm

theorem comap_induced : (induced S Ω (quot L M)).comap (Gam.toAut L M q) = h.barHom.range := by
  ext γ
  rw [h.mem_range_barHom]
  refine exists_congr fun g => and_congr_right fun hg => ?_
  rw [h.kernel_eq]
  refine and_congr_right fun e => ?_
  have hL := mem_nn_iff_act.2 hg.1.onto.le
  have hM := mem_nn_iff_act.2 e.le
  refine ⟨fun i => Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_), fun i y y' e => ?_⟩
  · exact ((induce_mk hL hM y).trans (i y _ rfl)).symm
  · exact ((DFunLike.congr_fun i _).trans ((induce_mk hL hM y).trans (congrArg _ (Subtype.ext e.symm)))).symm

/-- Proof of 35.3 (c): `h ↦ h̄` is injective by Theorem 33.7 (c). -/
private theorem injective_of_induces : Function.Injective h.barHom := fun g g' e => by
  have := h.pair.latL
  exact Subtype.ext (Induces.inj h.pair.posDef h.isLevel.2 g.2.1.1 g'.2.1.1 (h.induces_barHom g)
    (e ▸ h.induces_barHom g'))

omit h [DecidableEq ι] in
private theorem act_comp_permRep {Λ : Type} [Fintype Λ] [DecidableEq Λ] [MulAction (Cls L M ≃ₗ[ℤ] Cls L M) Λ] :
    ((permRep (Cls L M ≃ₗ[ℤ] Cls L M) Λ).comp (Gam.toAut L M q)).act =
      fun γ => .of fun x y => if x = Gam.toAut L M q γ • y then 1 else 0 :=
  funext fun _ => Matrix.ext (Crypto.funMatrix_apply _)

omit h in
/-- PAPER. Proposition 35.3 (c). -/
theorem _root_.QL.Pair.groupOfChain {c : ℕ → Submodule ℤ (Matrix ι ι ℚ)} {j₀ : ℕ} (hP : IsPair S N L) (hκ : 2 ≤ κ)
    (hc : IsChain (rr L N Ω) c j₀) : GroupOfChain S L N Ω κ (c 0) := by
  have h := hc.setup hP hκ
  have two_group : IsPGroup 2 (orthQ h.pair Ω h.mul_le) := h.isPGroup.of_injective _ h.injective_of_induces
  have image := h.comap_induced.trans h.range_barHom
  refine ⟨⟨_, rfl, finite_orthQ .., two_group, fun _ => act_eq_of_mem_OrthQ h.pair (h.le.trans rr_le_nn), _,
    h.injective_of_induces, h.range_barHom, h.induces_barHom⟩, fun r ν s sStar data γ => ?_,
    fun r ν s sStar Λ _ _ _ enc data stores => ?_⟩
  · classical
    rw [← image]
    exact data.inner_shift stores_id h.isLevel.1 h.isLevel.2 _
  · exact ⟨_, act_comp_permRep, image ▸ (data.hides stores h.isLevel.1 h.isLevel.2).comp _⟩

/-- 35.3 (c) for every `𝔮` with (31.2), which is the first term of its chain of powers, and for the map `barHom`. -/
theorem embedding : (Finite (orthQ h.pair Ω h.mul_le) ∧ IsPGroup 2 (orthQ h.pair Ω h.mul_le) ∧
      ∀ g ∈ OrthQ S L Ω q, act g.1 N = N) ∧
    (Function.Injective h.barHom ∧ ∀ g, Induces (quot L M) g.1.1 (Gam.toAut L M q (h.barHom g))) ∧
    ∀ {r ν : ℕ} {s sStar : ℝ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [MulAction (Cls L M ≃ₗ[ℤ] Cls L M) Λ]
      {enc : Label (Cls L M) r ν → Λ}, ClassData L S s sStar r ν →
      Stores (.id _) (occurring (Cls L M) L S Ω sStar r ν) enc →
      Hides ((permRep (Cls L M ≃ₗ[ℤ] Cls L M) Λ).comp (Gam.toAut L M q)) h.barHom.range
        (classState S Ω s sStar (quot L M) enc) := by
  obtain ⟨f, nil⟩ := h.nil
  have printed : GroupOfChain S L N Ω κ q :=
    nil.powChain_zero ▸ groupOfChain h.pair h.two_le (nil.isChain_powers h.pair)
  obtain ⟨O, same, finite, two_group, onto, -⟩ := printed.embedding
  obtain rfl : O = orthQ h.pair Ω h.mul_le := SetLike.coe_injective same
  refine ⟨⟨finite, two_group, onto⟩, ⟨h.injective_of_induces, h.induces_barHom⟩, fun data stores => ?_⟩
  obtain ⟨Δ, act, hides⟩ := printed.stored _ _ _ _ _ _ data stores
  rw [← act_comp_permRep] at act
  rw [h.range_barHom]
  exact ⟨fun g mem => act ▸ hides.one g mem, fun g notMem => act ▸ hides.zero g notMem⟩

/-! ## Definition 35.4 -/

variable (hx : Adapted (rr L N Ω) q x ε)
include hx

/-- Definition 35.4, first item: an element of `Γ(𝔮)` is `1 + ∑ t, a_t ε_t x̄_t` for exactly one family of integers
`0 ≤ a_t < 2^κ/ε_t`. -/
theorem existsUnique_digits (g : Gam L M q) :
    ∃! a : Fin D → ℕ, (∀ t, a t < 2 ^ κ / ε t) ∧ g = Gam.of L M q (∑ t, (a t * ε t) • x t) := by
  obtain ⟨X, hX, rfl⟩ := h.exists_of g
  refine (existsUnique_congr fun a => and_congr_right fun _ => ?_).1
    (hx.existsUnique_digits (one_le_two.trans h.two_le) hX)
  rw [eq_comm, h.of_eq_iff (hx.sum_mem a) hX]

private theorem of_ofBits_toBits (hn : n = κ * D - dimTwo (rr L N Ω) q) {X} (hX : X ∈ q) :
    Gam.of L M q (ofBits κ x ε (toBits κ x ε n X)) = Gam.of L M q X :=
  have hκ := one_le_two.trans h.two_le
  (h.of_eq_iff (hx.ofBits_mem _) hX).2 (hx.ofBits_toBits hκ (hn.trans (hx.length_places hκ).symm) hX)

/-- The strings of `κ D - D₂` bits are in bijection with the elements of `Γ(𝔮)`. -/
theorem bijective_ofBits (hn : n = κ * D - dimTwo (rr L N Ω) q) :
    Function.Bijective fun b : V n => Gam.of L M q (ofBits κ x ε b) := by
  have hκ := one_le_two.trans h.two_le
  refine ⟨fun b b' e => hx.eq_of_ofBits_sub_mem hκ (hn.trans (hx.length_places hκ).symm)
    ((h.of_eq_iff (hx.ofBits_mem _) (hx.ofBits_mem _)).1 e), fun g => ?_⟩
  obtain ⟨X, hX, rfl⟩ := h.exists_of g
  exact ⟨_, h.of_ofBits_toBits hx hn hX⟩

/-- The string of an element of `Γ(𝔮)`. -/
@[expose] noncomputable def code (hn : n = κ * D - dimTwo (rr L N Ω) q) : Gam L M q ≃ V n :=
  (Equiv.ofBijective _ (h.bijective_ofBits hx hn)).symm

/-- Definition 35.4: the string `b` represents the element `1 + ∑ t, a_t ε_t x̄_t`. -/
theorem code_symm (hn : n = κ * D - dimTwo (rr L N Ω) q) (b : V n) :
    (h.code hx hn).symm b = Gam.of L M q (ofBits κ x ε b) := rfl

theorem code_of (hn : n = κ * D - dimTwo (rr L N Ω) q) {X} (hX : X ∈ q) :
    h.code hx hn (Gam.of L M q X) = toBits κ x ε n X :=
  (Equiv.symm_apply_eq _).2 (h.of_ofBits_toBits hx hn hX).symm

/-- The product and the inverse on the strings. -/
theorem code_mul (hn : n = κ * D - dimTwo (rr L N Ω) q) (b b' : V n) :
    h.code hx hn ((h.code hx hn).symm b * (h.code hx hn).symm b') =
      toBits κ x ε n (ofBits κ x ε b + ofBits κ x ε b' + ofBits κ x ε b * ofBits κ x ε b') :=
  have mem {b : V n} := hx.ofBits_mem (κ := κ) b
  (congrArg _ (h.of_mul_of mem mem)).trans
    (h.code_of _ _ (add_mem (add_mem mem mem) (h.mul_le (Submodule.mul_mem_mul mem mem))))

@[inherit_doc code_mul]
theorem code_inv (hn : n = κ * D - dimTwo (rr L N Ω) q) (b : V n) : h.code hx hn ((h.code hx hn).symm b)⁻¹ =
    toBits κ x ε n (∑ i ∈ Finset.range ((Fintype.card ι + 1) * κ), (-ofBits κ x ε b) ^ i - 1) :=
  have ⟨mem, inv⟩ := h.inv_of (hx.ofBits_mem b) le_rfl
  (congrArg _ inv).trans (h.code_of _ _ mem)

end Setup

variable {c : ℕ → Submodule ℤ (Matrix ι ι ℚ)} {μ : List ℕ} {Y : ℕ → ℕ → Matrix ι ι ℚ}

private theorem IsChain.span_chainGen (hc : IsChain (rr L N Ω) c μ.length) (hx : Adapted (rr L N Ω) (c 0) x ε)
    (hY : IsGens c μ Y) (j : ℕ) : Submodule.span ℤ (Set.range fun t : Fin (gens D μ j) => chainGen x Y μ.length j t) ⊔
      extChain (rr L N Ω) c μ.length (j + 1) = extChain (rr L N Ω) c μ.length j := by
  rcases lt_or_ge j μ.length with hj | hj
  · rw [hc.extChain_of_le hj.le, hc.extChain_of_le (j := j + 1) hj, ← hY.span j hj]
    congr 2 with y
    simp [chainGen, gens, hj, Fin.exists_iff, eq_comm]
  · have e : Submodule.span ℤ (Set.range fun t : Fin (gens D μ j) => chainGen x Y μ.length j t) =
        extChain (rr L N Ω) c μ.length j := by
      rw [extChain, ite_eq_right hj.not_gt, ← hx.span, Submodule.smul_span, ← Set.range_smul, show gens D μ j = D by
        simp [gens, hj]]
      simp [chainGen, hj.not_gt]
    rw [e, sup_eq_left.2 (hc.extChain_anti j.le_succ)]

theorem IsChain.chainSum_mem (hc : IsChain (rr L N Ω) c μ.length) (hx : Adapted (rr L N Ω) (c 0) x ε)
    (hY : IsGens c μ Y) (j : ℕ) (z : V (gens D μ j)) :
    chainSum x Y μ.length j z ∈ extChain (rr L N Ω) c μ.length j :=
  sum_mem fun t _ => nsmul_mem
    ((hc.span_chainGen hx hY j).le (Submodule.mem_sup_left (Submodule.subset_span ⟨t, rfl⟩))) _

/-- PAPER. After Definition 35.4: this is an elementary abelian series of `Γ(𝔮)`, which is central if `j₀ = 0`. -/
theorem IsChain.isSeries (hc : IsChain (rr L N Ω) c μ.length) (hP : IsPair S N L) (hκ : 2 ≤ κ)
    (hx : Adapted (rr L N Ω) (c 0) x ε) (hY : IsGens c μ Y) :
    Stab.IsSeries (μ.length + κ - 1) (gens D μ) (chainLayer L N Ω κ c μ.length)
      (chainPhi L ((2 : ℤ) ^ κ • N) (c 0) x Y μ) ∧
    (μ.length = 0 → Stab.CentralSeries (μ.length + κ - 1) (chainLayer L N Ω κ c μ.length)) := by
  have h := hc.setup hP hκ
  have hr := rr_mul_rr (Ω := Ω) hP.le
  obtain ⟨-, -, -, normal, top, bot, two, -, central⟩ := hc.series hP hκ
  refine ⟨⟨by omega, fun j _ => ?_, top, bot, fun j _ => ?_⟩, fun h0 j _ => central h0 j⟩
  · rcases lt_or_ge j μ.length with hj | hj
    · exact hY.pos _ (by simp [gens, hj])
    · simpa [gens, hj, hx.finrank_eq] using (hP.finrank_rr (Ω := Ω)).1
  exact h.isLayer (hc.isIdeal hP.le j) (hc.isIdeal hP.le _) (normal j) (hc.extChain_sq hr j) (two j)
    (hc.span_chainGen hx hY j)

/-- The elements `X_(j,t)`, `j < j₀`, that the circuit of Theorem 36.3 computes. -/
@[expose]
noncomputable def chainGens {A : Type} [AddCommGroup A] [ZGen A] [LawfulZGen A] (D : ℕ) (c : ℕ → Submodule ℤ A)
    (j t : ℕ) : A :=
  (List.ofFn (spanGens D D (c j) (c (j + 1)))).getD t 0

theorem chainGens_eq {A : Type} [AddCommGroup A] [ZGen A] [LawfulZGen A] {c : ℕ → Submodule ℤ A} {j m : ℕ} (t : Fin m) :
    chainGens D c j t = spanGens D m (c j) (c (j + 1)) t := by
  rcases lt_or_ge t.1 D with h | h
  · simp [chainGens, spanGens, h]
  · simp [chainGens, spanGens, h, (List.length_filter_le ..).trans (List.length_finRange.trans_le h)]

theorem IsChain.adaptable [ZGen (Matrix ι ι ℚ)] [LawfulZGen (Matrix ι ι ℚ)] {j₀ j : ℕ} (hc : IsChain (rr L N Ω) c j₀)
    (hP : IsPair S N L)
    (hD : Module.finrank ℤ (rr L N Ω) = D) (hj : j < j₀) : Adaptable D (c j) (c (j + 1)) :=
  have le := hc.term_le hj.le
  ⟨hP.fg_rr.of_le le, Adaptable.finrank_lower ⟨hP.fg_rr, hD, le, hc.two_smul_le hj.le⟩, hc.anti j hj,
    (smul_mono_right (2 : ℤ) le).trans (hc.two_smul_le hj)⟩

theorem IsChain.isGens [ZGen (Matrix ι ι ℚ)] [LawfulZGen (Matrix ι ι ℚ)] (hc : IsChain (rr L N Ω) c μ.length)
    (hP : IsPair S N L)
    (hD : Module.finrank ℤ (rr L N Ω) = D) (pos : ∀ m ∈ μ, 1 ≤ m)
    (dim : ∀ j < μ.length, dimTwo (c j) (c (j + 1)) ≤ μ.getD j 0) : IsGens c μ (chainGens D c) := by
  refine ⟨pos, fun j hj t ht => ?_, fun j hj => ?_⟩
  · exact chainGens_eq (c := c) ⟨t, ht⟩ ▸ (hc.adaptable hP hD hj).spanGens_mem _
  · rw [← (hc.adaptable hP hD hj).span_spanGens (dim j hj), ← funext chainGens_eq]
    congr 2 with y
    simp [Fin.exists_iff, eq_comm]

/-- PAPER. After Table 36.1, first sentence: `𝖲` is the number of Theorem 32.16, with `w_i = μ_i + d` if `j₀ ≥ 1` and
`w_i = μ_i + 1` if `j₀ = 0`. -/
theorem _root_.QL.Adjoint.sz_eq_copies (r D : ℕ) (μ : List ℕ) (Rsq : ℚ) :
    sz r D μ Rsq = Stab.copies (Adjoint.len μ Rsq) (gens D μ) (if μ.length = 0 then 1 else dd r Rsq) := by
  rw [sz, mul_assoc, ww_pow_mul_ww']
  rfl

section
variable {r k i : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

/-- The map with the matrix `x`. -/
private def toMap (G : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ →ₗ[ℤ] Matrix (Fin r) (Fin r) ℚ :=
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ LinearMap.mulRight ℤ G

private theorem toMap_mul (x y) : toMap G x * toMap G y = toMap G (x * G * y) :=
  (Matrix.map_mul ..).symm.trans (congrArg ratM (mul_assoc ..).symm)

private theorem mem_smul_nn (hG : Matrix.PosDef G) {c : ℤ} {X} :
    X ∈ (2 * c) • nn (sharp (ratM G) (integerVectors _)) (integerVectors _) ↔ ∃ e, X = (2 : ℤ) • toMap G (c • e) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨_, hZ, rfl⟩ := Sieve.nn_sharp_std.le hY
    obtain ⟨e, rfl⟩ := (Sieve.mem_nn hG).1 hZ
    exact ⟨e, by rw [map_smul, ← mul_smul]; rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨_, Sieve.ratM_mem_nn.2 ((Sieve.mem_nn hG).2 ⟨e, rfl⟩), by rw [map_smul, ← mul_smul]; rfl⟩

private theorem mem_layer_iff {g : Sieve.Gamma G k} :
    g ∈ Sieve.Gamma.layer G k i ↔ ∃ e, .ofInt G k ((2 : ℤ) ^ i • e) = g := by
  have h (e) : (Sieve.Gamma.ofInt G k ((2 : ℤ) ^ i • e)).mat = 2 ^ i • (Sieve.Gamma.ofInt G k e).mat := by
    ext
    rw [Matrix.smul_apply, nsmul_eq_mul]
    simp [Sieve.Gamma.ofInt, -zsmul_eq_mul]
  exact ⟨fun ⟨e, he⟩ => ⟨Sieve.Gamma.lift ⟨e⟩, Sieve.Gamma.ext (by rw [h, Sieve.Gamma.ofInt_lift, he])⟩,
    fun ⟨e, he⟩ => ⟨_, he ▸ h e⟩⟩

end

/-- PAPER. After Definition 35.2: for `J ⊆ J^♯` and `Ω = ∅` the groups `Γ(2^(i+1) 𝔫)` are the groups `Γ_i` of Definition
2.4; `κ = k + 1`, and `x * G` is the map with the matrix `x`. -/
theorem exists_gamma_equiv {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    let J := ℤ^r
    let n := nn (sharp (ratM G) J) J
    ∃ e : Sieve.Gamma G k ≃* Gam (sharp (ratM G) J) ((2 : ℤ) ^ (k + 1) • J) ((2 : ℤ) • n),
      (∀ x, e (.ofInt G k x) = Gam.of _ _ _ ((2 : ℤ) • ratM (x * G))) ∧
      ∀ i g, e g ∈ Gam.sub _ _ _ ((2 : ℤ) ^ (i + 1) • n) ↔ g ∈ Sieve.Gamma.multiples G k i := by
  intro J n
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hP := isPair_dualLat hG
  have hc : IsChain (rr (sharp (ratM G) J) J []) (fun _ => (2 : ℤ) • n) 0 :=
    (isChain_zero_iff (rr_mul_rr hP.le)).2 (by rw [rr_nil])
  have h := hc.setup hP (κ := k + 1) (by omega)
  have id (i) : IsIdeal ((2 : ℤ) • n) ((2 : ℤ) ^ (i + 1) • n) := by simpa [extChain] using hc.isIdeal hP.le i
  have q {X} : X ∈ (2 : ℤ) • n ↔ ∃ e, X = (2 : ℤ) • toMap G e := by simpa using mem_smul_nn hG (c := 1)
  let f x := Gam.of (sharp (ratM G) J) ((2 : ℤ) ^ (k + 1) • J) ((2 : ℤ) • n) ((2 : ℤ) • toMap G x)
  have eq {x y} : f x = f y ↔ Sieve.Gamma.ofInt G k x = .ofInt G k y := by
    rw [eq_comm, h.of_eq_iff (q.2 ⟨_, rfl⟩) (q.2 ⟨_, rfl⟩), rr_nil, pow_succ', mem_smul_nn hG, Sieve.Gamma.ofInt_eq_iff,
      ← smul_sub, ← map_sub]
    exact exists_congr fun e => (smul_right_inj two_ne_zero).trans
      (((Matrix.map_injective Int.cast_injective).comp (Sieve.isRegular hG).right).eq_iff.trans sub_eq_iff_eq_add')
  have lift (x) : f (Sieve.Gamma.ofInt G k x).lift = f x := eq.2 (Sieve.Gamma.ofInt_lift _)
  have mul (x y : Sieve.Gamma G k) : f (x * y).lift = f x.lift * f y.lift := by
    rw [h.of_mul_of (q.2 ⟨_, rfl⟩) (q.2 ⟨_, rfl⟩), eq.2 (((x * y).ofInt_lift.trans
      (congrArg₂ _ x.ofInt_lift y.ofInt_lift).symm).trans (Sieve.Gamma.ofInt_mul ..))]
    refine congrArg (Gam.of _ _ _) ?_
    simp only [map_add, map_nsmul, smul_mul_smul_comm, toMap_mul]
    module
  let φ := MonoidHom.mk' (fun g : Sieve.Gamma G k => f g.lift) mul
  replace lift (x) : φ (.ofInt G k x) = f x := lift x
  have bij : Function.Bijective φ := by
    refine ⟨fun x y e => x.ofInt_lift.symm.trans ((eq.1 e).trans y.ofInt_lift), fun g => ?_⟩
    obtain ⟨_, hX, rfl⟩ := h.exists_of g
    obtain ⟨x, rfl⟩ := q.1 hX
    exact ⟨_, lift x⟩
  have lay (i) : (Sieve.Gamma.layer G k i).map φ = Gam.sub _ _ _ ((2 : ℤ) ^ (i + 1) • n) := by
    ext g
    rw [h.mem_sub (id i), pow_succ' _ i]
    simp only [Subgroup.mem_map, mem_layer_iff, show ∀ X, X ∈ _ • n ↔ _ from fun _ => mem_smul_nn hG (c := 2 ^ i)]
    constructor <;> rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exacts [⟨_, ⟨e, rfl⟩, (lift _).symm⟩, ⟨_, ⟨e, rfl⟩, lift _⟩]
  exact ⟨.ofBijective φ bij, lift, fun i g => lay i ▸ Subgroup.mem_map_iff_mem bij.1⟩

end QL.Pair
