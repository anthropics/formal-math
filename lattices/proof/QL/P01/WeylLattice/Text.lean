/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.WeylLattice.Integral
public import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.Weyl.Product
import QL.P01.Weyl.Dim
import QL.P01.Shape.Dominance
import QL.P01.WeylLattice.Products
import QL.NumberField.Place.Span
import QL.LinAlg.Tensor.Two

/-! # Weyl modules: the running text of Sections 15.2 and 20 -/

public section

namespace QL.HermitianLattice

open Matrix Shape

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {δ : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ν ν' : Shape δ} {d : ι → ℕ} {d' : κ → ℕ} (U : HermitianLattice E (Fin δ) 𝕜)

/-! ### Definition 15.10 and the text after it -/

/-- PAPER. P01, after Definition 15.10: the columns of `m ω_g` match the factors of `(∧^g U)^(⊗ m)`. -/
theorem nonempty_matching_pow {g : ℕ} (hg : g ≤ δ) (m : ℕ) : Nonempty (Matching (m • ω δ g).len fun _ : Fin m => g) :=
  nonempty_matching fun k _ => by
    rcases g.eq_zero_or_pos with rfl | h0
    · simp [len_smul_ω hg, *, eq_comm]
    simp only [len_smul_ω hg, Finset.filter_const]
    split_ifs <;> simp [cols_ω h0 hg]

theorem VW_const [CharZero E] {g : ℕ} (hg : g ≤ δ) (m : ℕ) :
    VW δ (fun _ : Fin m => g) E =
      .span E {z | ∃ x : Fin g → Fin δ → E, z = tensorOfFamily fun _ : Fin m => QL.wedge x} := by
  have : Infinite E := .of_injective _ Nat.cast_injective
  rw [VW_eq_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨γ, rfl⟩
    exact ⟨fun r => γ.col (r.castLE hg), rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨of fun a b => if h : b.1 < g then x ⟨b, h⟩ a else 0, funext fun A => Finset.prod_congr rfl fun i _ => ?_⟩
    refine congrArg (QL.wedge · _) ?_
    ext r a
    simp

variable [NumberField E]

variable [U.Full]

/-- Definition 15.10: products of the same factors in another order are identified by the permutation of the factors. -/
theorem reindex_word (σ : Matching d d') : (U.word d).reindex (σ.word δ) = U.word d' :=
  HermitianLattice.ext (σ.reindex.carries.unique (carries_word d'))
    (by simpa only [Metric.rep_wordRep] using! U.metric.reindex_rep σ.reindex)

/-- Definition 15.10: `L_ν(U)` in a product of the factors of `𝒯_ν(U)` in another order. -/
theorem reindex_weyl (σ : Matching ν.len d) :
    (weylLattice ν U).reindex (σ.word δ) = ((U.word d).saturatedCut (VW δ d E)).asLattice := by
  refine HermitianLattice.ext (Submodule.ext fun y => ?_) (congrArg HermitianLattice.metric (U.reindex_word σ) :)
  rw [mem_reindex, mem_weylLattice, σ.comp_mem_VW, ← mem_reindex, reindex_word]
  rfl

/-- After Definition 15.10: `L_(m,g)` is the intersection of `(∧^g U)^(⊗ m)` with the span over `E` of the powers `w^m`
of the decomposable vectors `w`. -/
theorem reindex_weyl_smul_ω {g m : ℕ} (hg : g ≤ δ) (σ : Matching (m • ω δ g).len fun _ : Fin m => g) :
    (weylLattice (m • ω δ g) U).reindex (σ.word δ) = ((U.word fun _ : Fin m => g).saturatedCut
      (Submodule.span E {z | ∃ x : Fin g → Fin δ → E, z = tensorOfFamily fun _ : Fin m => QL.wedge x})).asLattice := by
  rw [reindex_weyl, VW_const hg]

/-- After Definition 15.10: `L_(m,δ) = (∧^δ U)^(⊗ m)` has rank one. -/
theorem weyl_top (m : ℕ) : (∀ σ : Matching (m • ω δ δ).len fun _ : Fin m => δ,
      (weylLattice (m • ω δ δ) U).reindex (σ.word δ) = U.word fun _ : Fin m => δ) ∧
      (weylLattice (m • ω δ δ) U).rank = 1 :=
  have e : weylLattice (m • ω δ δ) U = U.word (m • ω δ δ).len :=
    HermitianLattice.ext (Submodule.ext fun _ => and_iff_left ((V_smul_ω_top (F := E) m).ge trivial)) rfl
  ⟨fun σ => e ▸ U.reindex_word σ, rk_weylLattice.trans (dimV_smul_ω_top m)⟩

omit [U.Full] in
/-- PAPER. P01, after Definition 15.10: `L_0 = 𝓞`. -/
theorem weyl_zero [AllPlaces E 𝕜] : Fintype.card (Tab (0 : Shape δ)) = 1 ∧ weylLattice 0 U = free .std ∧
    (weylLattice 0 U).rank = 1 ∧ (weylLattice 0 U).deg = 0 := by
  have : IsEmpty (Fin (0 : Shape δ).cols) := ⟨fun i => by simpa using i.2⟩
  have c : Fintype.card (Tab (0 : Shape δ)) = 1 := Fintype.card_unique
  have e : weylLattice 0 U = free .std := by
    refine HermitianLattice.ext
      ((inf_eq_left.2 fun _ _ => (zero_smul ℕ (ω δ δ) ▸ V_smul_ω_top (F := E) 0).ge trivial).trans
      (.trans ?_ ((wordMod_idealPi (𝔞 := fun _ => 1) (by simp)).trans (by simp [free, ofIdeals, idealPow]))))
      (Metric.ext (funext fun v => Matrix.ext fun A B => ?_))
    · exact congrArg tensorSpanOfFamily (Subsingleton.elim ..)
    · simp [weylLattice_h, Metric.word, wordMat, free, ofIdeals, Metric.std, Subsingleton.elim A B]
  refine ⟨c, e, e ▸ (rk_eq_card _).trans c, ?_⟩
  simpa [e, free, Metric.std] using
    deg_ofIdeals (ι := Tab (0 : Shape δ)) (E := E) (𝕜 := 𝕜) .std (𝔞 := fun _ => 1) (by simp)

/-! ### Section 20 -/

open Finset Nat in
/-- PAPER. (20.2) in Fact 20.2 (Dimension): `rk L_ν = dim V_ν = ∏_(a < b) 𝖽_ab(ν) / (b - a) = 𝖽(ν) / ∏_(k < δ) k!`. -/
theorem weyl_dim (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (ν : Shape δ) : (weylLattice ν U).rank = dimV ν ∧
    (dimV ν : ℚ) = ∏ a, ∏ b ∈ Ioi a, (ν.dd a b : ℚ) / ((b : ℚ) - a) ∧
      ∏ a, ∏ b ∈ Ioi a, (ν.dd a b : ℚ) / ((b : ℚ) - a) = ν.ddProd / ∏ k ∈ range δ, (k ! : ℚ) := by
  refine ⟨rk_weylLattice, dimV_eq_prod ν, (dimV_eq_prod ν).symm.trans (eq_div_of_mul_eq (by positivity) ?_)⟩
  exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (dimV_mul_factorial ν)

/-- PAPER. Fact 20.2 (Dimension), last sentence: `rk L_(m,g) ≤ (m + 1)^(g(δ-g))`, `rk L_ν ≤ (1 + ν_1)^(δ(δ-1)/2)` and
`𝖽(ν) ≤ (ν_1 + δ - 1)^(δ(δ-1)/2)`. -/
theorem rk_weyl_le (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] :
    (∀ m g, (weylLattice (m • ω δ g) U).rank ≤ (m + 1) ^ (g * (δ - g))) ∧
    (∀ ν : Shape δ, (weylLattice ν U).rank ≤ (1 + ν.cols) ^ (δ * (δ - 1) / 2)) ∧
      ∀ ν : Shape δ, ν.ddProd ≤ ((ν.cols : ℤ) + δ - 1) ^ (δ * (δ - 1) / 2) :=
  ⟨fun m g => rk_weylLattice.trans_le (dimV_smul_ω_le m g), fun ν => rk_weylLattice.trans_le (dimV_le ν), ddProd_le⟩

/-- A map whose kernel on `b` is `a` induces an injective map on `b / a`, with the same bounds for the norms. -/
theorem OpLe.exists_subquot {κ : Type} [Fintype κ] [AllPlaces E 𝕜] {M : HermitianLattice E ι 𝕜} {A : Matrix κ ι E}
    {h' : Metric E κ 𝕜} {c : Place E 𝕜 → ℝ} (hA : M.OpLe A h' c) (hc : ∀ v, 0 ≤ c v) {a b : M.Saturated} (hab : a ≤ b)
    (hk : ∀ x ∈ b.1, A *ᵥ x = 0 ↔ x ∈ a.1) :
    ∃ C, C * quotientMatrix a.span = A ∧ imageUnder C (M.subquotient a b).carrierModule = imageUnder A b.1 ∧
      Set.InjOn C.mulVec (M.subquotient a b).carrierModule ∧ (M.subquotient a b).OpLe C h' c := by
  have hq := ker_quotientMatrix a.span
  obtain ⟨C, e, hC⟩ := OpLe.exists_pushForward (M := b.asLattice) (fun v x hx => hA v x (spanAt_mono b.2.le v hx)) hc
    (quotientMatrix_surjective _) (hq.trans_le (Sat.span_le_span.2 hab))
    (hq.trans_le (Submodule.span_le.2 fun x hx => (hk x (hab hx)).2 hx))
  refine ⟨C, e, (imageUnder_imageUnder ..).trans (e ▸ rfl), ?_, hC⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  refine LinearMap.sub_mem_ker_iff.1 (hq.ge (Submodule.subset_span ((hk _ (sub_mem hx hy)).1 ?_)))
  rw [← e, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
  exact h

/-- Theorem 20.16 (b): `‖R_α‖² = Π_α ≤ Π(α)` and `‖R_α‖² ≤ 𝖽(ν)` at every place. -/
theorem mapNorm_path_sq (α : Path ν ν') (v : Place E 𝕜) :
    let n := ((weylLattice ν U).tensor (weylLattice ν' U)).operatorNorm (α.R.map Rat.cast)
      (weylLattice α.shape U).metric v
    n ^ 2 = pieceNorm Path.R α ∧ n ^ 2 ≤ ν.pathNorm α.tab ∧ n ^ 2 ≤ ν.ddProd := by
  intro n
  have e : n ^ 2 = pieceNorm Path.R α := (congrArg (· ^ 2) ((decompHyp_path ν ν').mapNorm_eq α v)).trans
    (Real.sq_sqrt (Rat.cast_pos.2 ((decompHyp_path ν ν').pieceNorm_pos α)).le)
  exact ⟨e, e.trans_le (mod_cast α.pieceNorm_le), e.trans_le (mod_cast α.pieceNorm_le_ddProd)⟩

/-- `B_(≤ α)` for the filtration of Theorem 20.16, a saturated submodule of `B = L_ν ⊗ L_ν'`. -/
@[expose] noncomputable def pathLE (α : Path ν ν') : ((weylLattice ν U).tensor (weylLattice ν' U)).Saturated :=
  saturatedCut _ (extQ E (filLE (VV ν ν' ℚ) Path.R α))

/-- `B_(< α)` for the filtration of Theorem 20.16, a saturated submodule of `B = L_ν ⊗ L_ν'`. -/
@[expose] noncomputable def pathLT (α : Path ν ν') : ((weylLattice ν U).tensor (weylLattice ν' U)).Saturated :=
  saturatedCut _ (extQ E (filLT (VV ν ν' ℚ) Path.R α))

/-- `B = 𝒯(U) ∩ X(E)` is `L_ν ⊗ L_ν'` for `X = V_ν ⊗ V_ν'`. -/
theorem modIn_VV : modIn ((U.word ν.len).tensor (U.word ν'.len)).carrierModule (VV ν ν' ℚ) =
    ((weylLattice ν U).tensor (weylLattice ν' U)).carrierModule := by
  rw [tensor_weylLattice, modIn, extQ_VV]
  rfl

theorem coe_pathLE (α : Path ν ν') :
    (U.pathLE α).1 = modLE ((U.word ν.len).tensor (U.word ν'.len)).carrierModule (VV ν ν' ℚ) Path.R α := by
  rw [modLE, modIn_VV]
  rfl

theorem coe_pathLT (α : Path ν ν') :
    (U.pathLT α).1 = modLT ((U.word ν.len).tensor (U.word ν'.len)).carrierModule (VV ν ν' ℚ) Path.R α := by
  rw [modLT, modIn_VV]
  rfl

/-- The `B_(≤ α)` form a filtration of `L_ν ⊗ L_ν'`, in which `B_(< α)` precedes `B_(≤ α)`. -/
private theorem filtration_path (ν ν' : Shape δ) : Nonempty (Path ν ν') ∧ Monotone (U.pathLE (ν := ν) (ν' := ν')) ∧
    (∀ α : Path ν ν', U.pathLT α ≤ U.pathLE α) ∧ (∀ α : Path ν ν', IsTop α → U.pathLE α = ⊤) ∧
    (∀ α : Path ν ν', IsBot α → U.pathLT α = ⊥) ∧ ∀ α α' : Path ν ν', α' ⋖ α → U.pathLT α = U.pathLE α' := by
  simp only [Monotone, Sat.le_iff, Sat.ext_iff, coe_pathLE, coe_pathLT]
  refine ⟨Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_),
    modLE_mono, fun _ _ h => ⟨h.1, extQ_mono inf_le_left h.2⟩,
    fun _ h => (modLE_of_isTop h).trans U.modIn_VV, fun _ => (isWeylFil_path ν ν').modLT_of_isBot,
    fun _ _ => modLT_eq_modLE⟩
  have := Fintype.card_eq_zero_iff.1 h
  have e := (isWeylFil_path ν ν').eq_zero (F := ℚ) (x := tensorOfTwo (hw ν ℚ) (hw ν' ℚ))
    (extQ_VV.ge (mem_tensorBy hw_mem_V hw_mem_V)) isEmptyElim
  simpa [tensorOfTwo, hw] using congrFun e (top ν, top ν')

/-- `R_α` induces an injective map `C` of the quotient `B_(≤ α) / B_(< α)` to `L_λ(α)`, of norm at most `𝖽(ν)^(1/2)` at
every place. -/
private theorem exists_induced_path [AllPlaces E 𝕜] (α : Path ν ν') :
    let Q := ((weylLattice ν U).tensor (weylLattice ν' U)).subquotient (U.pathLT α) (U.pathLE α)
    ∃ C, C * quotientMatrix (U.pathLT α).span = α.R.map Rat.cast ∧ Q.MapsTo C (weylLattice α.shape U) ∧
      Set.InjOn C.mulVec Q.carrierModule ∧ Q.OpLe C (weylLattice α.shape U).metric fun _ => √ν.ddProd := by
  intro Q
  have hi {x} (hx : x ∈ (U.pathLE α).1) := (isWeylFil_path ν ν').integral
    (((carries_word ν.len).kron (carries_word ν'.len)).mem_iff (isWeylFil_path ν ν').reindex) α (U.coe_pathLE α ▸ hx)
  obtain ⟨C, e, hm, h⟩ := OpLe.exists_subquot (A := α.R.map Rat.cast) (h' := (weylLattice α.shape U).metric)
    (c := fun _ => √ν.ddProd) ((opLe_iff_operatorNorm_le _ fun _ => Real.sqrt_nonneg _).2 fun v => Real.le_sqrt_of_sq_le
      (U.mapNorm_path_sq α v).2.2)
    (fun _ => Real.sqrt_nonneg _) ((U.filtration_path ν ν').2.2.1 α) fun x hx => U.coe_pathLT α ▸ (hi hx).2
  refine ⟨C, e, fun y hy => ?_, h⟩
  obtain ⟨x, hx, e⟩ := mem_imageUnder.1 (hm.le (mem_imageUnder.2 ⟨y, hy, rfl⟩))
  exact e ▸ (hi hx).1

/-- PAPER. Section 20, first sentence: by Theorem 20.16, `L_ν ⊗ L_ν'` has a filtration whose successive quotients are
mapped injectively to Weyl modules, by `𝓞`-linear maps of norm at most `𝖽(ν)^(1/2)`. The term `upTo α` has the preceding
term `below α`. -/
theorem exists_filtration_tensor (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] [AllPlaces E 𝕜] (ν ν' : Shape δ) :
    ∃ upTo below : Path ν ν' → ((weylLattice ν U).tensor (weylLattice ν' U)).Saturated,
      Nonempty (Path ν ν') ∧ Monotone upTo ∧ (∀ α, below α ≤ upTo α) ∧ (∀ α, IsTop α → upTo α = ⊤) ∧
        (∀ α, IsBot α → below α = ⊥) ∧ (∀ α α', α' ⋖ α → below α = upTo α') ∧
        ∀ α, let Q := ((weylLattice ν U).tensor (weylLattice ν' U)).subquotient (below α) (upTo α)
          ∃ C, Q.MapsTo C (weylLattice α.shape U) ∧ Set.InjOn C.mulVec Q.carrierModule ∧
            ∀ v, Q.operatorNorm C (weylLattice α.shape U).metric v ≤ √ν.ddProd := by
  obtain ⟨nonempty, monotone, le, last, first, next⟩ := U.filtration_path ν ν'
  refine ⟨U.pathLE, U.pathLT, nonempty, monotone, le, last, first, next, fun α => ?_⟩
  obtain ⟨C, -, maps, injective, norm⟩ := U.exists_induced_path α
  exact ⟨C, maps, injective, (opLe_iff_operatorNorm_le _ fun _ => Real.sqrt_nonneg _).1 norm⟩

end QL.HermitianLattice
