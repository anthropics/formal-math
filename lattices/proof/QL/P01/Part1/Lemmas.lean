/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.SignGroup
public import QLStatement.P01.Lemmas.Groups.Hilbert
public import QL.Close.Short.FP
import QL.P01.LongCircuits.Bridge
import QL.P01.Stab.Conversion.Staged
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Data.ZModule.Hermite
import QL.Data.Matrix.Det
import QL.Quantum.Stages.Rules.Forms
import QL.P01.Sieve.Group.ClassState
import QL.P01.Sieve.Group.PolyGamma
import QL.P01.Sieve.Stages
import QL.Quantum.Built.Prepare.Regev.Step
import QL.Quantum.Stages.Trial

/-! # The trusted forms of the results of Sections 2 to 4, from the lemmas of the library -/

public section

namespace QL.Sieve

open F2

open LinearMap.BilinForm (mem_perp)
open Crypto Crypto.Quantum Matrix Staged Stab Gamma IntLat Ket Pair Machine
open Module (finrank)
open scoped Pointwise

section
variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

/-- PAPER. Beginning of Section 2: the dual basis, and `J ⊆ J^♯`. -/
theorem dual_basis (hG : Matrix.PosDef G) : Set.range (ofDual G) = dualLat G ∧
    (∀ i j, (ratM G).bilin (Pi.single i 1) (ofDual G (Pi.single j 1)) = if i = j then 1 else 0) ∧
    (∀ j, (Pi.single j 1 : Fin r → ℚ) = ∑ l, (G l j : ℚ) • ofDual G (Pi.single l 1)) ∧ integerVectors
    (Fin r) ≤ dualLat G :=
  ⟨range_ofDual hG, pair_single_ofDual hG, single_eq_sum_ofDual hG, std_le_sharp⟩

/-- PAPER. Beginning of Section 2: `O(L)` is finite, for every lattice `L`. -/
theorem finite_isometries {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.PosDef) (L : Submodule ℤ (Fin r → ℚ))
    [L.IsLattice ℚ] : {h | IsIsometry S L S L h}.Finite := by
  have finite : (Pair.Orth S L : Set (GL (Fin r) ℚ)).Finite := finite_Orth hS
  refine (finite.image Units.val).subset fun h hh => ?_
  have square : h.det * S.det * h.det = S.det := by simpa only [det_mul, det_transpose] using congrArg det hh.form
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det h).2 (isUnit_of_mul_isUnit_right (square ▸ hS.isUnit_det))
  exact ⟨u, hh, rfl⟩

/-- PAPER. Beginning of Section 2: `O(J) = O(J^♯)` consists of the integer matrices `h` with `hᵀ G h = G`, and it is
finite. -/
theorem isometries_finite (hG : Matrix.PosDef G) :
    let O (L : Submodule ℤ (Fin r → ℚ)) := {h | IsIsometry (ratM G) L (ratM G) L h}
    O (integerVectors _) = ratM '' {h | hᵀ * G * h = G} ∧ O (dualLat G) = O (integerVectors _) ∧
      (O (integerVectors _)).Finite :=
  ⟨isometries_std hG, Set.ext fun _ => isIsometry_sharp_iff hG.map_intCast, finite_isometries hG.map_intCast _⟩

/-- PAPER. Beginning of Section 2: `𝔫` consists of integer matrices, it is closed under composition and free abelian of
rank `r²`; `h` acts trivially on `J^♯ / 2J` if and only if `h - 1 ∈ 2𝔫`. -/
theorem maps_into (hG : Matrix.PosDef G) : {X | ∀ y ∈ dualLat G, X *ᵥ y ∈ ℤ^r} = ratM '' nn G ∧
    (∀ X ∈ nn G, ∀ Y ∈ nn G, X * Y ∈ nn G) ∧ Module.Free ℤ (nn G) ∧ finrank ℤ (nn G) = r ^ 2 ∧
    ∀ h, (∀ y ∈ dualLat G, (ratM h - 1) *ᵥ y ∈ (2 : ℤ) • ℤ^r) ↔ ∃ X ∈ nn G, h - 1 = 2 • X :=
  have ⟨closed, free, rank⟩ := nn_closed_free hG
  ⟨nn_sharp_std, closed, free, rank.trans (by simp), fun _ => fixesModTwo_iff⟩

/-- PAPER. Proposition 2.3. -/
theorem signsOf (hG : Matrix.PosDef G) : SignsOf G :=
  have boolean := signs_boolean hG
  { four _ := eq_one_of_four hG
    bijection := bijOn_one_sub hG
    closed _ hp _ hp' := ⟨(boolean.comm hp hp').eq, boolean.mul hp hp', boolean.sub hp hp', boolean.join hp hp'⟩
    boolean := ⟨boolean.finite, boolean.boolean⟩
    product _ hp _ hp' := boolean.one_sub_mul hp hp'
    sum := ⟨boolean.ncard_atoms_le.trans_eq (Fintype.card_fin r), fun _ => boolean.eq_sum_atoms⟩
    image _ hp := congrArg SetLike.coe (act_ratM_sharp hp)
    summands := ⟨bijOn_image hG, fun _ => mem_atoms_iff hG⟩
    unit u norm :=
      have hu : quad G u = 1 := Int.cast_eq_one.1 ((quad_map (Int.castRingHom ℚ) G u).symm.trans norm)
      ⟨vecMulVec_mul_mem_atoms hG hu, image_vecMulVec_mul hG hu⟩ }

/-- PAPER. After Proposition 2.3: the greatest element of `𝔅(J)` is the sum of the atoms; it is the identity map if and
only if `J` is unimodular. -/
theorem greatest_sign (hG : Matrix.PosDef G) : let q := ∑ᶠ a ∈ atoms (BB G), a
    q ∈ BB G ∧ (∀ p ∈ BB G, q * p = p) ∧ (q = 1 ↔ IsUnimodularSummand G ⊤) := by
  let := (signs_boolean hG).booleanAlgebra
  obtain ⟨sum, one⟩ := top_BB hG
  simp only [← sum, one]
  exact ⟨(⊤ : BB G).2, fun p hp => le_top (a := (⟨p, hp⟩ : BB G)), (and_iff_right (top_sup_eq _)).symm⟩

/-- PAPER. After Proposition 2.3: for unimodular `J`, parts (c) and (d) contain the uniqueness of the decomposition into
indecomposable orthogonal summands. -/
theorem unique_decomposition (hG : Matrix.PosDef G) (unimodular : IsUnimodularSummand G ⊤) :
    ∃! D : Set (Submodule ℤ (Fin r → ℤ)), (∀ P ∈ D, G.bilin.IsIndecomposable P) ∧
      (D.Pairwise fun P Q => ∀ u ∈ P, ∀ v ∈ Q, (ratM G).bilin (ratV v) (ratV u) = 0) ∧ sSup D = ⊤ := by
  have orth (P Q : Submodule ℤ (Fin r → ℤ)) :
      (∀ u ∈ P, ∀ v ∈ Q, (ratM G).bilin (ratV v) (ratV u) = 0) ↔ P ≤ G.bilin.perp Q := by
    simp only [bilin_map, eq_intCast, Int.cast_eq_zero, SetLike.le_def, mem_perp]
  simpa only [orth] using existsUnique_decomposition hG unimodular.2

/-- PAPER. After Definition 3.4: the coordinates in the dual basis identify `J^♯ / 2^κ J` with `ℤ^r / 2^κ G ℤ^r`. -/
theorem classes_spec (hG : Matrix.PosDef G) (κ : ℕ) :
    (ofDual G).Injective ∧ Set.range (ofDual G) = dualLat G ∧ ∀ n n',
    (Submodule.Quotient.mk n : Classes G κ) = Submodule.Quotient.mk n' ↔
      ∃ u : Fin r → ℤ, ofDual G n - ofDual G n' = 2 ^ κ • ratV u :=
  ⟨ofDual_injective hG, range_ofDual hG, fun _ _ => mk_eq_mk_iff hG⟩

/-- PAPER. Lemma 2.5, but for `isGroup`. -/
theorem groupOf (hG : Matrix.PosDef G) (hk : 1 ≤ k) : GroupOf G k where
  matrix := ⟨(toMap hG).toAddEquiv, coe_toMap hG, fun x j => (toMap_mulVec hG x j).trans (pi_eq_sum_univ' _).symm,
    toMap_mul hG⟩
  projection u y := toMap_vecMulVec hG u y
  action := ⟨toAut G k,
    fun _ _ same => (faithful hG).eq_of_smul_eq_smul fun a => DFunLike.congr_fun same a,
    fun _ _ _ => ofInt_smul_of_eq hG, fun _ => mem_hidden_iff_ofDual hG⟩
  normal i := ⟨layer G k i, rfl, normal_layer, fun _ _ => ⟨inv_mul_mem_layer, mul_inv_mem_layer⟩⟩
  layers i hi N N' hN hN' _ := by
    obtain rfl : N = layer G k i := SetLike.coe_injective hN
    obtain rfl : N' = layer G k (i + 1) := SetLike.coe_injective hN'
    refine ⟨(exists_layer_equiv hi).imp fun _ h z => ⟨_, h z⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Subgroup.mem_center_iff.2 fun x => x.induction_on fun x => QuotientGroup.eq.2 (commutator_mem_layer hz x)
  hidden := ⟨hidden k hG, rfl,
    fun _ hg => ⟨mul_self_of_mem_hidden hG hg, fun _ hg' => (commute_of_mem_hidden hG hg hg').eq⟩,
    ⟨fixing hG, (exists_fixing_equiv hG hk).nonempty, fun _ => .rfl⟩, exists_closure_eq_hidden hG,
    fun _ hg low => Subgroup.mem_bot.1 (hidden_inf_layer_one hG hk ▸ Subgroup.mem_inf.2 ⟨hg, low⟩)⟩
  strings := bits_bijective

private theorem signsUpTo_eq (hG : Matrix.PosDef G) (i : ℕ) : signsUpTo G k i = upTo k hG i :=
  closure_signs_union hG

/-- PAPER. Beginning of Section 4: `μ`; `Γ_k = {0}`, `H Γ_k = H`; `signsUpTo` is the product `H Γ_i`. -/
theorem sieve_parameters (hG : Matrix.PosDef G) :
    outcomes r (k + 1) = r ^ 2 + ⌈Real.logb 2 (16 * (k + 1) * (r + 1))⌉₊ ∧ multiples G k k = {1} ∧
      ↑(signsUpTo G k k) = signs G k ∧ ∀ i, ↑(signsUpTo G k i) = signs G k * multiples G k i := by
  obtain ⟨number, last, top, product⟩ := sieve_notation (k := k) hG
  simp only [signsUpTo_eq hG, top]
  exact ⟨number, congrArg SetLike.coe last, rfl, product⟩

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- PAPER. Lemma 4.2 (a). -/
theorem isotypic_sum (hG : Matrix.PosDef G) {i : ℕ} (_hi : i < k) (Δ : Gamma G k →* H ≃ₗᵢ[ℂ] H) (Φ : H)
    (hides : HidesIn Δ (signsUpTo G k (i + 1)) Φ) :
    (Pairwise fun η η' => inner ℂ (isotypicPart Δ i η Φ) (isotypicPart Δ i η' Φ) = 0) ∧
      ∑ η, isotypicPart Δ i η Φ = Φ :=
  (signsUpTo_eq hG _ ▸ hides).components_sum

/-- PAPER. Lemma 4.2 (b). -/
theorem isotypic_coeff (hG : Matrix.PosDef G) {i : ℕ} (_hi : i < k) (Δ : Gamma G k →* H ≃ₗᵢ[ℂ] H) (Φ : H)
    (hides : HidesIn Δ (signsUpTo G k (i + 1)) Φ) (η : V (r * r)) (g : Gamma G k) :
    (∀ v, g ∈ (signsUpTo G k (i + 1) : Set (Gamma G k)) * {digit G k i v} →
      inner ℂ (isotypicPart Δ i η Φ) (Δ g (isotypicPart Δ i η Φ)) =
        (-1) ^ (η ⬝ᵥ v).val * ‖isotypicPart Δ i η Φ‖ ^ 2) ∧
    (g ∉ signsUpTo G k i → inner ℂ (isotypicPart Δ i η Φ) (Δ g (isotypicPart Δ i η Φ)) = 0) := by
  rw [signsUpTo_eq hG] at hides
  simpa only [signsUpTo_eq hG] using hides.components_coeff η g

/-- PAPER. After Lemma 4.2: on the space of the vectors that `Δ(Γ_(i+1))` fixes, `P_η` is the orthogonal projection onto
the isotypic component for the character `2^i z ↦ (-1)^(η·z)`. -/
theorem isotypic_projection {G : Matrix (Fin r) (Fin r) ℤ} (i : ℕ) (Δ : Gamma G k →* H ≃ₗᵢ[ℂ] H)
    (η : V (r * r)) (Ξ : H) (fixed : ∀ γ ∈ multiples G k (i + 1), Δ γ Ξ = Ξ) :
    let component := {Ψ | (∀ γ ∈ multiples G k (i + 1), Δ γ Ψ = Ψ) ∧
      ∀ z, Δ (digit G k i z) Ψ = (-1 : ℂ) ^ (η ⬝ᵥ z).val • Ψ}
    isotypicPart Δ i η Ξ ∈ component ∧ ∀ Ψ ∈ component, inner ℂ Ψ (Ξ - isotypicPart Δ i η Ξ) = 0 :=
  isotypicPart_projects η fixed

end

/-- PAPER. Proposition 4.4, of the circuit of Construction 4.3. The register `j` has the basis states `Z j`; it is
filled up with ancillas (`e j`), so that all have the same basis states `Y`, and there the circuit `T j` acts as `Δ
j`. -/
theorem conversion_hides (hG : Matrix.PosDef G) {i : ℕ} (_hi : i < k) {Y : Type} [Fintype Y] [DecidableEq Y]
    {Z : Fin (r * r + 1) → Type} [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)] (e : ∀ j, Z j ↪ Y)
    (T : Fin (r * r + 1) → Action (Gamma G k) Y) (Δ : ∀ j, Representation (Gamma G k) (Z j)) (Φ : ∀ j, Z j → ℂ)
    (acts : ∀ j, ∃ U : Representation (Gamma G k) Y, ∀ g, (T j g).mat = U.act g)
    (along : ∀ j g a, ((T j g).mat · (e j a)) = Function.extend (e j) ((Δ j).act g · a) 0)
    (hides : ∀ j, Hides (Δ j) (signsUpTo G k (i + 1)) (Φ j)) :
    ∃ Δ' : Representation (Gamma G k) (Node r Y), (∀ g, (Action.onNode 1 (r * r) T g).mat = Δ'.act g) ∧
      Hides Δ' (signsUpTo G k i)
        ((map (fresh (r * r)) ⨾ central (digit G k i) T).mat *ᵥ fun y => ∏ j, Function.extend (e j) (Φ j) 0 (y j)) := by
  choose U acts using acts
  simp only [signsUpTo_eq hG] at hides ⊢
  have placed j (φ : Z j → ℂ) : funMatrix (e j) *ᵥ φ = Function.extend (e j) φ 0 := funext fun y => by
    by_cases mem : ∃ a, e j a = y
    · obtain ⟨a, rfl⟩ := mem
      rw [funMatrix_mulVec_apply (e j).injective, (e j).injective.extend_apply]
    · rw [funMatrix_mulVec_of_ne fun a same => mem ⟨a, same.symm⟩, Function.extend_apply' _ _ _ mem, Pi.zero_apply]
  have filled j : Hides (U j) (upTo k hG (i + 1)) (Function.extend (e j) (Φ j) 0) :=
    placed j _ ▸ (hides j).map (funMatrix_isometry (e j).injective) fun g => Matrix.ext fun y a => by
      rw [mul_funMatrix_apply, ← acts]
      exact congrFun ((along j g a).trans (placed j _).symm) y
  refine ⟨nodeRep U, Action.Is.onNode (e := id) acts, ?_⟩
  rw [mat_seq, mat_map, ← mulVec_mulVec]
  convert hides_nodeOp filled using 2
  · exact Action.Is.mat_central (e := id) acts _
  · exact Stab.fresh_mulVec (μ := r * r) fun j => Function.extend (e j) (Φ j) 0

/-- PAPER. After Proposition 4.4: the operations of Construction 4.3 are unitary. -/
theorem conversion_unitary (i : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
    (T : Fin (r * r + 1) → Action (Gamma G k) Y) (Δ : Fin (r * r + 1) → Representation (Gamma G k) Y)
    (acts : ∀ j g, (T j g).mat = (Δ j).act g) : IsUnitary (central (digit G k i) T).mat :=
  Action.Is.mat_central (e := id) acts _ ▸ isUnitary_nodeOp Δ

/-- PAPER. Construction 4.3, the representation: on the summand with index `y`, `Δ(g)` is `Δ_j(g)` on the registers `j`
with `y_j = 1`, and the identity on the other registers and on the qubits of the `η_j`. -/
theorem onNode_mulVec {Y : Type} [Fintype Y] [DecidableEq Y] (T : Fin (r * r + 1) → Action (Gamma G k) Y)
    (Δ : Fin (r * r + 1) → Representation (Gamma G k) Y) (acts : ∀ j g, (T j g).mat = (Δ j).act g) (g : Gamma G k)
    (y : V (r * r + 1)) (φ : Fin (r * r + 1) → V (r * r) → ℂ) (Φ : Fin (r * r + 1) → Y → ℂ) :
    (Action.onNode 1 (r * r) T g).mat *ᵥ tensorOfTwo (ket y) (fun x => ∏ j, tensorOfTwo (φ j) (Φ j) (x j)) =
      tensorOfTwo (ket y) fun x => ∏ j, tensorOfTwo (φ j) (if y j = 1 then (Δ j).act g *ᵥ Φ j else Φ j) (x j) := by
  refine (congrArg (· *ᵥ _) (Action.Is.onNode (e := id) acts g)).trans ((nodeRep_mulVec Δ g y φ Φ).trans ?_)
  refine congrArg (tensorOfTwo (ket y)) (funext fun x => ?_)
  refine (tensorOfFamily_apply ..).trans (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp

/-- PAPER. Lemma 4.9. -/
theorem liftingMaps (hG : Matrix.PosDef G) (hk : 1 ≤ k) : LiftingMaps G k where
  first := by
    obtain ⟨residues, first, rank, corank⟩ := lift_first hG hk
    refine ⟨_, fun z => ?_, signsUpTo_eq hG 1 ▸ first, rank, corank⟩
    refine exists_congr fun g => and_congr_right fun _ => ?_
    simp only [residue, funext_iff, ← finProdFinEquiv.forall_congr_right, Equiv.symm_apply_apply, Prod.forall, eq_comm]
  next i two le g hg := by
    simp only [signsUpTo_eq hG] at hg ⊢
    exact (lift_next hG two le hg).imp_right And.right

end

/-- PAPER. Definition 4.1: if the circuits `T` carry out `Δ`, then `onSnd T` is the controlled action
`|x⟩|Ξ⟩ ↦ |x⟩ Δ(x) |Ξ⟩`. -/
theorem onSnd_controls {Γ Y : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] [Fintype Y] [DecidableEq Y]
    (Δ : Representation Γ Y) (T : Action Γ Y) (acts : ∀ g, (T g).mat = Δ.act g) (x : Γ) (Ξ : Y → ℂ) :
    (onSnd T).mat *ᵥ tensorOfTwo (ket x) Ξ = tensorOfTwo (ket x) (Δ.act x *ᵥ Ξ) := by
  rw [mat_onSnd, funext acts, ctl_mulVec_tensorOfTwo_ket]

/-- PAPER. Construction 4.3, operation 2, and the proof of Proposition 4.4: among `D + 1` vectors of a space of
dimension `D` there is a relation, and `leastRel` is the least one. -/
theorem leastRel_least {D : ℕ} (η : Fin (D + 1) → V D) :
    IsRelation η (leastRel η) ∧ ∀ y, IsRelation η y → Bits.val (leastRel η) ≤ Bits.val y :=
  leastRel_eq_iff.1 rfl

open Classical in
/-- PAPER. Lemma 4.8, for every group; `prep` puts the register into the state `Φ`, and `T` carries out `Δ`. -/
theorem simon_subspaces {Γ Y : Type} [Group Γ] [Enc Γ] [Fintype Y] [DecidableEq Y] (Δ : Representation Γ Y)
    (T : Action Γ Y) (acts : ∀ g, (T g).mat = Δ.act g) (Φ : Y → ℂ) {K : Subgroup Γ} (hides : Hides Δ K Φ) {n D : ℕ}
    (F : V n → Γ) (S : Submodule (ZMod 2) (V n)) (codim : finrank (ZMod 2) (V n ⧸ S) ≤ D)
    (fibers : ∀ v v', (F v)⁻¹ * F v' ∈ K ↔ v + v' ∈ S) (prep : Staged Unit Y) (state : (prep.mat · ()) = Φ) :
    let R : Trial (V n) := .born (prep ⨾ map (0, ·) ⨾ estimate T F) Prod.fst
    let dual := {o : V n | ∀ z ∈ S, o ⬝ᵥ z = 0}
    (∃ μ, R.HasLaw μ ∧ ∀ o, μ.real o = if o ∈ dual then (Nat.card dual : ℝ)⁻¹ else 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ μ, (Trial.each (D + ⌈Real.logb 2 (1 / ε)⌉₊) fun _ => R).HasLaw μ ∧
      1 - ε ≤ μ.prob {o | orth o = S} := by
  subst state
  intro R dual
  have : Nonempty Y := by_contra fun empty => by
    have := not_nonempty_iff.1 empty
    simpa [nsq] using hides.nsq_eq
  have law : R.HasLaw _ := hasLaw_fourier acts hides.nsq_eq F
  obtain ⟨uniform, found⟩ := simon hides fibers codim
  refine ⟨⟨_, law, uniform⟩, fun ε pos lt => ⟨_, .each fun _ => law, (found ε pos lt).trans_eq ?_⟩⟩
  exact congrArg _ (Set.ext fun x => by simp only [← mem_orth]; exact (SetLike.ext'_iff (p := orth x)).symm)

/-- After Lemma 2.5, on the machine. -/
theorem gamma_products : ∃ᵈ (s : Source) (C : ℕ), GammaProducts s.plain C := by
  have input := Poly.given (ι := Σ (r k : ℕ) (G : Matrix (Fin r) (Fin r) ℤ), Gamma G k × Gamma G k)
    (x := fun x => (x.2.2.1, UnaryNumber.mk x.2.1, x.2.2.2))
  have level := input.snd.fst
  obtain ⟨s, C, computes⟩ := Poly.exists_fp (f := fun x => (x.2.2.2.1 * x.2.2.2.2, x.2.2.2.1⁻¹)) <|
    (Poly.formMod level input.fst).share fun form =>
      (Poly.gamma_mul level.weaken form input.snd.snd.fst.weaken input.snd.snd.snd.weaken).mk
        (.gamma_inv level.weaken form input.snd.snd.fst.weaken)
  exact ⟨s, C, computes C le_rfl⟩

/-- The matrix `M` with `Y = E M`. -/
private noncomputable abbrev SpanningTuple.coords (x : SpanningTuple) : Matrix (Fin x.r) (Fin x.ν) ℤ :=
  of fun i j => ((ratM x.G *ᵥ vecs x.Y j) i).num

private theorem SpanningTuple.comb_coords (x : SpanningTuple) :
    comb (dualTuple x.form 1) x.coords = x.Y := by
  rw [comb_dualTuple, Matrix.one_mul]
  exact funext fun j => (congrArg _ (dualVec_symm x.form (x.Y j)).symm).trans (LinearEquiv.apply_symm_apply ..)

private theorem SpanningTuple.spans_coords (x : SpanningTuple) : Sieve.Spans x.coords :=
  have : (dualLat x.G).IsLattice ℚ := isLattice_sharp x.form.map_intCast
  (spans_comb_iff ((isBasis_dualTuple x.form).2 (by simp))).1 (x.comb_coords ▸ x.spans)

private theorem SpanningTuple.sure_text (x : SpanningTuple) :
    x.text.Sure ⊤ (· = (vecs (split x.r x.Y).1, (split x.r x.Y).2)) := by
  have : (dualLat x.G).IsLattice ℚ := isLattice_sharp x.form.map_intCast
  refine .step_bind (.step_bind (.step_bind (.step_bind (.step_bind (.pure ?_)))))
  conv_rhs => rw [← x.comb_coords, split_comb ((isBasis_dualTuple x.form).2 (by simp)) x.spans_coords, comb_dualTuple,
    Matrix.one_mul]
  rfl

private theorem SpanningTuple.feas_text {Γ : Ctx} {x : Γ.ι → SpanningTuple} (gram : Poly Γ fun i => (x i).G)
    (tuple : Poly Γ fun i => vecs (x i).Y) : Brisk Γ (fun _ => ⊤) fun i => (x i).text := by
  have rows := gram.enum_of_matrix
  have columns := tuple.enum_of_fun
  have entries : Poly (Γ.all fun i => Fin (x i).r → ℚ) fun p j => ((ratM (x p.1).G *ᵥ p.2.1) j).num :=
    ((Poly.const 1).mulVec gram.weaken.matrix_intCast .var).fun_map (φ := fun _ => Rat.num) Poly.var.rat_num
  have numbers := tuple.fun_map (φ := fun i y j => ((ratM (x i).G *ᵥ y) j).num) entries
  keep dual := gram.matrix_intCast.matrix_inv
  keep coords : Poly Γ fun i => (x i).coords := .transpose rows numbers.matrix_of
  keep normal := Poly.hnf columns coords
  keep transform := Poly.hnfTransform columns coords fun i => spans_iff.1 (x i).spans_coords
  keep basis := (Poly.const 1).matrix_mul rows dual transform.matrix_intCast
  exact .pure (basis.transpose_sq.rows.mk normal)

/-- Lemma 3.3, with the program. -/
theorem tuple_form : ∃ᵈ (s : Source) (C : ℕ), TupleForm s.plain C := by
  have input := Poly.given (x := fun x : SpanningTuple => (x.G, vecs x.Y))
  obtain ⟨s, C, runs⟩ := (SpanningTuple.feas_text input.fst input.snd).exists_fp SpanningTuple.sure_text
  have spec (x : SpanningTuple) :=
    have : (dualLat x.G).IsLattice ℚ := isLattice_sharp x.form.map_intCast
    split_spec (Fintype.card_fin x.r) x.spans
  refine ⟨s, C, fun r ν G form => ?_, fun x => ⟨_, (spec x).1⟩, fun x => (spec x).2, runs C le_rfl⟩
  have : (dualLat G).IsLattice ℚ := isLattice_sharp form.map_intCast
  exact bijOn_comb (Fintype.card_fin r)

end QL.Sieve
