/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.KEM.NTT
public import QL.P01.MLWE.Rounded
public import QLStatement.P01.Side.Range
import QL.Num.Special.Exp
import QL.Comb.Sums
import QL.Lattice.Module.Ideals

/-! The distributions of keys and ciphertexts in ML-KEM and ML-DSA (Section 12.5), and the proof of Lemma 12.13. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.KEM

open MLWE MeasureTheory ProbabilityTheory

/-! ### The laws of one coefficient -/

/-- A distribution on `[-B, B]` with mean `0` and second moment `V`. -/
structure Centered (σ : Measure ℤ) (B : ℕ) (V : ℚ) : Prop where
  prob : IsProbabilityMeasure σ
  bound : ∀ᵐ x : ℤ ∂σ, |x| ≤ B
  mean : ∫ x : ℤ, (x : ℝ) ∂σ = 0
  moment : ∫ x : ℤ, (x : ℝ) ^ 2 ∂σ = V

private theorem integral_uniformOn {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α)
    (f : α → ℝ) : ∫ x, f x ∂uniformOn (s : Set α) = (∑ x ∈ s, f x) / s.card := by
  have integrable : IntegrableOn f s .count := by
    rw [← Set.biUnion_of_singleton (s : Set α)]
    exact integrableOn_finset_iUnion.2 fun _ _ => integrableOn_singleton (hx := by simp)
  rw [uniformOn, ProbabilityTheory.cond, integral_smul_measure, setIntegral_finset _ integrable]
  simp [div_eq_inv_mul, Measure.real]

/-- The number of ones in a string of bits. -/
@[expose] def ones {η : ℕ} (b : Fin η → Bool) : ℤ := ∑ j, (b j).toInt

private theorem ones_nonneg {η : ℕ} (b : Fin η → Bool) : 0 ≤ ones b :=
  Finset.sum_nonneg fun j _ => by cases b j <;> simp

private theorem ones_le {η : ℕ} (b : Fin η → Bool) : ones b ≤ η :=
  calc ones b ≤ ∑ _ : Fin η, 1 := Finset.sum_le_sum fun j _ => by cases b j <;> simp
    _ = η := by simp

theorem abs_ones_sub {η : ℕ} (b c : Fin η → Bool) : |ones b - ones c| ≤ η :=
  abs_sub_le_of_nonneg_of_le (ones_nonneg b) (ones_le b) (ones_nonneg c) (ones_le c)

/-- The first two moments of `ones` over all strings. -/
private theorem sum_ones (η : ℕ) : ∑ b : Fin η → Bool, (ones b : ℝ) = 2 ^ η * η / 2 ∧
    ∑ b : Fin η → Bool, (ones b : ℝ) ^ 2 = 2 ^ η * η * (η + 1) / 4 := by
  induction η with
  | zero => simp [ones]
  | succ η ih =>
    have ones_cons (x : Bool) (b : Fin η → Bool) :
        ones (Fin.consEquiv (fun _ => Bool) (x, b)) = x.toInt + ones b := by
      simp [ones, Fin.sum_univ_succ]
    simp only [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, ones_cons]
    simp [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, ih.2]
    constructor <;> ring

private theorem integral_binomial (η : ℕ) (f : ℤ → ℝ) :
    ∫ x, f x ∂binomial η = (∑ b : Fin η → Bool, ∑ c : Fin η → Bool, f (ones b - ones c)) / 4 ^ η := by
  rw [binomial, integral_map (Measurable.aemeasurable .of_discrete) (Measurable.aestronglyMeasurable .of_discrete),
    ← Finset.coe_univ, integral_uniformOn, Fintype.sum_prod_type]
  simp [ones, ← mul_pow]

theorem centered_binomial (η : ℕ) : Centered (binomial η) η (η / 2) where
  prob := by unfold binomial; infer_instance
  bound := (ae_map_iff (Measurable.aemeasurable .of_discrete) .of_discrete).2 (.of_forall fun b => abs_ones_sub b.1 b.2)
  mean := by
    rw [integral_binomial]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
  moment := by
    have four_pow : (4 : ℝ) ^ η = 2 ^ η * 2 ^ η := by rw [← mul_pow]; norm_num
    rw [integral_binomial, four_pow]
    simp [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_ones]
    field

/-- The string with its first bit flipped. -/
private def flipFirst {η : ℕ} (b : Fin (η + 1) → Bool) : Fin (η + 1) → Bool := Function.update b 0 !b 0

private theorem flipFirst_involutive {η : ℕ} : Function.Involutive (flipFirst (η := η)) := fun b => by
  simp [flipFirst]

private theorem ones_flipFirst_ne {η : ℕ} (b : Fin (η + 1) → Bool) : ones (flipFirst b) ≠ ones b := by
  cases first : b 0 <;> simp [ones, flipFirst, Fin.sum_univ_succ, first]

/-- Flipping one bit maps the pairs of strings that give `0` injectively to pairs that do not. -/
theorem binomial_zero_le {η : ℕ} (h : 1 ≤ η) : (binomial η).real {0} ≤ 1 / 2 := by
  obtain ⟨η, rfl⟩ := Nat.exists_eq_add_of_le' h
  let balanced : Set ((Fin (η + 1) → Bool) × (Fin (η + 1) → Bool)) := {b | ones b.1 - ones b.2 = 0}
  have flip_mem (b) (hb : b ∈ balanced) : Prod.map flipFirst id b ∈ balancedᶜ := fun hb' =>
    ones_flipFirst_ne b.1 ((sub_eq_zero.1 hb').trans (sub_eq_zero.1 hb).symm)
  have le_compl : balanced.ncard ≤ balancedᶜ.ncard :=
    Set.ncard_le_ncard_of_injOn _ flip_mem (flipFirst_involutive.injective.prodMap Function.injective_id).injOn
  rw [binomial, map_measureReal_apply .of_discrete .of_discrete, unif_real,
    div_le_iff₀ (by exact_mod_cast Nat.card_pos), ← Set.ncard_add_ncard_compl balanced]
  change (balanced.ncard : ℝ) ≤ _
  num

private theorem card_Icc (η : ℕ) : ((Finset.Icc (-η : ℤ) η).card : ℝ) = 2 * η + 1 := by
  have length : (η + 1 - -η : ℤ) = (2 * η + 1 : ℕ) := by push_cast; ring
  rw [Int.card_Icc, length, Int.toNat_natCast]
  push_cast; rfl

theorem centered_flat (η : ℕ) : Centered (flat η) η (η * (η + 1) / 3) where
  prob := isProbabilityMeasure_uniformOn (Set.finite_Icc ..) ⟨0, by simp⟩
  bound := (ae_cond_mem .of_discrete).mono fun _ h => abs_le.2 h
  mean := by rw [flat, ← Finset.coe_Icc, integral_uniformOn, Finset.sum_Icc_neg_intCast, zero_div]
  moment := by
    rw [flat, ← Finset.coe_Icc, integral_uniformOn, Finset.sum_Icc_neg_intCast_sq, card_Icc]
    push_cast
    field_simp

theorem flat_zero_le {η : ℕ} (h : 1 ≤ η) : (flat η).real {0} ≤ 1 / 2 := by
  rw [flat, Measure.real, ← Finset.coe_Icc, ← Finset.coe_singleton, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, card_Icc, Finset.inter_singleton_of_mem (by simp),
    Finset.card_singleton, Nat.cast_one]
  exact one_div_le_one_div_of_le two_pos (by num)

/-- `η - b` is uniform on `[-η, η]` for `b` uniform on `[0, 2 η]`. -/
theorem hasLaw_flat (η : ℕ) : HasLaw (fun b : Fin (2 * η + 1) => (η : ℤ) - (b : ℕ)) (flat η) (unif _) := by
  refine ⟨.of_discrete, uniformOn_map_bijOn ⟨fun b _ => ?_, fun b _ b' _ e => Fin.ext ?_, fun y hy => ?_⟩⟩
  · simp only [Set.mem_Icc]
    omega
  · simpa using e
  · rw [Set.mem_Icc] at hy
    exact ⟨⟨(η - y).toNat, by omega⟩, trivial, by dsimp only; omega⟩

/-! ### Vectors with small coefficients -/

variable {n q k d m η η' : ℕ}

theorem coefLe_samplePolyCBD (b : Fin k → Fin (n * (2 * η)) → Bool) : CoefLe η fun i => samplePolyCBD (b i) :=
  fun _ _ => by exact abs_ones_sub _ _

private theorem ones_lt {m : ℤ} (nonneg : 0 ≤ m) (le : m ≤ η) : ones (fun j : Fin η => decide ((j : ℤ) < m)) = m := by
  lift m to ℕ using nonneg
  have toInt_eq (j : Fin η) : (decide ((j : ℤ) < m)).toInt = if j.1 < m then 1 else 0 := by
    by_cases h : j.1 < m <;> simp [h]
  simp only [ones, toInt_eq, Finset.sum_boole, Fin.card_filter_val_lt]
  omega

/-- The bits of SamplePolyCBD, grouped by coefficient. -/
private def group (n η : ℕ) : (Fin (n * (2 * η)) → Bool) ≃ (Fin n → (Fin η → Bool) × (Fin η → Bool)) :=
  ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans (.curry ..)).trans <| .piCongrRight fun _ =>
    ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans (.curry ..)).trans (finTwoArrowEquiv _)

private theorem samplePolyCBD_eq (b : Fin (n * (2 * η)) → Bool) (j) :
    samplePolyCBD b j = ones (group n η b j).1 - ones (group n η b j).2 := rfl

/-- A coefficient `x` is sampled from `x⁺` ones in the first half and `x⁻` ones in the second. -/
theorem exists_samplePolyCBD {v : Fin n → ℤ} (h : ∀ j, |v j| ≤ η) :
    ∃ b : Fin (n * (2 * η)) → Bool, samplePolyCBD b = v := by
  refine ⟨(group n η).symm fun j => (fun i => decide ((i : ℤ) < max (v j) 0), fun i => decide ((i : ℤ) < max (-v j) 0)),
    funext fun j => ?_⟩
  have range := abs_le.1 (h j)
  rw [samplePolyCBD_eq, Equiv.apply_symm_apply, ones_lt (by omega) (by omega), ones_lt (by omega) (by omega)]
  omega

private theorem abs_sub_fin_le (b : Fin (2 * η + 1)) : |(η : ℤ) - (b : ℕ)| ≤ η := by
  rw [abs_le]
  omega

theorem coefLe_s₁ (c : DSA.Coins n q k d η) : CoefLe η c.s₁ := fun i j => abs_sub_fin_le (c.2.1 i j)

theorem coefLe_s₂ (c : DSA.Coins n q k d η) : CoefLe η c.s₂ := fun i j => abs_sub_fin_le (c.2.2 i j)

variable [NeZero n]

theorem CoefLe.rows_roundedErr {B R : ℕ} {e : Fin m → Fin n → ℤ} (he : CoefLe B e) {χ : ZMod q → ℤ}
    (hχ : ∀ x, |χ x| ≤ R) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (s : Fin d → Negacyclic ℤ n) :
    CoefLe (B + R) (rows (roundedErr χ A s (polys e))) := fun i j => by
  simp only [rows, roundedErr, roundBy, polys, Pi.add_apply, map_add,
    Negacyclic.coefficients_ofCoefficients, Nat.cast_add]
  exact (abs_add_le ..).trans (add_le_add (he i j) (hχ _))

/-! ### The joint law of matrix, secret and error -/

/-- `A` is uniform; `A` and the coefficients of `s` and `e` are independent, with the laws `σ` and `τ`. -/
structure Draws {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (σ τ : Measure ℤ)
    (A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (s : Ω → Fin d → Negacyclic ℤ n)
      (e : Ω → Fin m → Negacyclic ℤ n) :
      Prop where
  uniform : HasLaw A (unif _) P
  lawS : ∀ i j, HasLaw (fun x => (s x i).coefficients j) σ P
  lawE : ∀ i j, HasLaw (fun x => (e x i).coefficients j) τ P
  indep : iIndepFun (fun p x => coef (s x) (e x) p) P
  indepA : IndepFun A (fun x p => coef (s x) (e x) p) P

theorem unif_prod {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Finite α] [Finite β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] : unif (α × β) = (unif α).prod (unif β) := by
  rw [uniformOn_prod, Set.univ_prod_univ]

/-- A uniform matrix, and for every coefficient its own uniform coins. -/
theorem Draws.of_coins [NeZero q] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ τ : Measure ℤ} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] {S T : Type} [MeasurableSpace S]
    [MeasurableSpace T] [Finite S] [Finite T] [Nonempty S] [Nonempty T] [MeasurableSingletonClass S]
    [MeasurableSingletonClass T] {f : S → ℤ} {g : T → ℤ} (hf : HasLaw f σ (unif S)) (hg : HasLaw g τ (unif T))
    {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {b : Ω → Fin d → Fin n → S} {c : Ω → Fin m → Fin n → T}
    (h : HasLaw (fun x => (A x, b x, c x)) (unif _) P) :
    Draws P σ τ A (fun x => polys fun i j => f (b x i j)) fun x => polys fun i j => g (c x i j) := by
  let law (p : (Fin d ⊕ Fin m) × Fin n) : Measure ℤ := p.1.elim (fun _ => σ) fun _ => τ
  have prob (p) : IsProbabilityMeasure (law p) := by obtain ⟨_ | _, _⟩ := p <;> assumption
  let F (y : (Fin d → Fin n → S) × (Fin m → Fin n → T)) (p) :=
    coef (polys fun i j => f (y.1 i j)) (polys fun i j => g (y.2 i j)) p
  have preimage_box (s : (Fin d ⊕ Fin m) × Fin n → Set ℤ) : F ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => Set.univ.pi fun j => f ⁻¹' s (.inl i, j)) ×ˢ
        (Set.univ.pi fun i => Set.univ.pi fun j => g ⁻¹' s (.inr i, j)) := by
    ext
    simp [F, coef, polys]
  have law_F : HasLaw F (Measure.pi law) (unif _) := by
    refine ⟨Measurable.aemeasurable .of_discrete, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [Measure.map_apply .of_discrete .of_discrete, preimage_box, unif_prod, Measure.prod_prod]
    simp [unif_pi, Fintype.prod_prod_type, law, ← hf.map_eq, ← hg.map_eq, Measure.map_apply .of_discrete .of_discrete]
  rw [unif_prod] at h
  have law_matrix : HasLaw A (unif _) P := measurePreserving_fst.hasLaw.comp h
  have law_coins : HasLaw (fun x => (b x, c x)) (unif _) P := measurePreserving_snd.hasLaw.comp h
  have law_coefs : HasLaw (fun x => F (b x, c x)) (Measure.pi law) P := law_F.comp law_coins
  have law_coef (p) : HasLaw (fun x => F (b x, c x) p) (law p) P :=
    (measurePreserving_eval law p).hasLaw.comp law_coefs
  have indep_coins : IndepFun A (fun x => (b x, c x)) P := (indepFun_iff_hasLaw_prodMk_prod law_matrix law_coins).2 h
  exact
    { uniform := law_matrix
      lawS i j := law_coef (.inl i, j)
      lawE i j := law_coef (.inr i, j)
      indep := (iIndepFun_iff_hasLaw_pi_pi law_coef).2 law_coefs
      indepA := indep_coins.comp measurable_id (ψ := F) .of_discrete }

/-- A uniform matrix and uniform bits give centered binomial coefficients. -/
private theorem draws_samplePolyCBD [NeZero q] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {b : Ω → Fin d → Fin (n * (2 * η)) → Bool}
    {b' : Ω → Fin m → Fin (n * (2 * η')) → Bool} (h : HasLaw (fun x => (A x, b x, b' x)) (unif _) P) :
    Draws P (binomial η) (binomial η') A (fun x => polys fun i => samplePolyCBD (b x i))
      fun x => polys fun i => samplePolyCBD (b' x i) := by
  have (η : ℕ) := (centered_binomial η).prob
  have law (η : ℕ) : HasLaw (fun b : (Fin η → Bool) × (Fin η → Bool) => ones b.1 - ones b.2) (binomial η) (unif _) :=
    ⟨Measurable.aemeasurable .of_discrete, rfl⟩
  have grouped : HasLaw (fun x => (A x, fun i => group n η (b x i), fun i => group n η' (b' x i))) (unif _) P :=
    (hasLaw_unif_equiv ((Equiv.refl _).prodCongr ((Equiv.piCongrRight fun _ => group n η).prodCongr
      (.piCongrRight fun _ => group n η')))).comp h
  exact (Draws.of_coins (law η) (law η') grouped :)

theorem Draws.prob_zero_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ τ : Measure ℤ}
    {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {s e} (h : Draws P σ τ A s e) (h0 : σ.real {0} ≤ 1 / 2) :
    P.real {x | s x = 0} ≤ (1 / 2) ^ (d * n) := by
  let zero (p : Fin d × Fin n) : Set Ω := {x | (s x p.1).coefficients p.2 = 0}
  have eq_iInter : {x | s x = 0} = ⋂ p, zero p := by
    ext x
    simp only [zero, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall, funext_iff (f := s x)]
    exact forall_congr' fun i => Negacyclic.coefficients_eq_zero.symm.trans funext_iff
  have indep : iIndepFun (fun (p : Fin d × Fin n) x => (s x p.1).coefficients p.2) P :=
    h.indep.precomp (g := Prod.map Sum.inl id) (Sum.inl_injective.prodMap Function.injective_id)
  have zero_le (p) : P.real (zero p) ≤ 1 / 2 := ((h.lawS p.1 p.2).measureReal_eq (p := (· = 0)) trivial).trans_le h0
  calc P.real {x | s x = 0} = ∏ p, P.real (zero p) := by
        rw [eq_iInter, Measure.real, indep.meas_iInter (s := zero) fun p => ⟨{0}, trivial, rfl⟩, ENNReal.toReal_prod]
        rfl
    _ ≤ ∏ _ : Fin d × Fin n, 1 / 2 := Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun p _ => zero_le p
    _ = (1 / 2) ^ (d * n) := by simp

/-- A matrix whose transforms `Â` are uniform is uniform. -/
private theorem IsNTT.hasLaw_matOf [NeZero q] {hat inv : Arr n q → Arr n q} {mul} (h : IsNTT hat inv mul) (β : Type)
    [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β] :
    HasLaw (fun c : (Fin m → Fin d → Arr n q) × β => (matOf inv c.1, c.2)) (unif _) (unif _) :=
  hasLaw_unif_equiv ((Equiv.ofBijective _ h.bijective_matOf).prodCongr (.refl β))

variable {a : ℕ} {ζ : ZMod q}

/-- Key generation of ML-KEM. -/
theorem IsRoot.draws_key [NeZero q] (h : IsRoot a ζ) : Draws (unif (Coins (2 ^ a) q k η)) (binomial η) (binomial η)
    (fun c => matOf (nttInv ζ) c.1) (fun c => polys c.s) fun c => polys c.e :=
  draws_samplePolyCBD (h.isNTT.hasLaw_matOf _)

/-- Encryption: the matrix is `Aᵀ`, the secret `y`, the error `e₁`. -/
theorem IsRoot.draws_enc [NeZero q] (h : IsRoot a ζ) :
    Draws (unif (Coins (2 ^ a) q k η × EncCoins (2 ^ a) k η η')) (binomial η) (binomial η')
      (fun c => matOf (nttInv ζ) fun i j => c.1.1 j i) (fun c => polys fun i => samplePolyCBD (c.2.1 i))
      fun c => polys fun i => samplePolyCBD (c.2.2.1 i) := by
  let regroup : Coins (2 ^ a) q k η × EncCoins (2 ^ a) k η η' ≃ (_ × _ × _) × _ × _ :=
    { toFun := fun ((A, key), y, e₁, e₂) => ((fun i j => A j i, y, e₁), key, e₂)
      invFun := fun ((A, y, e₁), key, e₂) => ((fun i j => A j i, key), y, e₁, e₂)
      left_inv _ := rfl
      right_inv _ := rfl }
  have law_all := hasLaw_unif_equiv regroup
  rw [unif_prod] at law_all
  have law : HasLaw (fun c : Coins (2 ^ a) q k η × EncCoins (2 ^ a) k η η' => ((fun i j => c.1.1 j i), c.2.1, c.2.2.1))
      (unif _) (unif _) := measurePreserving_fst.hasLaw.comp law_all
  have : IsProbabilityMeasure (unif (Coins (2 ^ a) q k η × EncCoins (2 ^ a) k η η')) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  refine draws_samplePolyCBD ?_
  simpa only [Function.comp_def] using (h.isNTT.hasLaw_matOf _).comp law

/-- Key generation of ML-DSA. -/
theorem draws_dsa [NeZero q] (h : DSA.IsRoot a ζ) : Draws (unif (DSA.Coins (2 ^ a) q m d η)) (flat η) (flat η)
    (fun c => matOf (DSA.nttInv ζ) c.1) (fun c => polys c.s₁) fun c => polys c.s₂ :=
  have := (centered_flat η).prob
  have : IsProbabilityMeasure (unif (DSA.Coins (2 ^ a) q m d η)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  .of_coins (hasLaw_flat η) (hasLaw_flat η) (h.isNTT.hasLaw_matOf _)

/-! ### Small solutions are unique -/

open Ideal Finset

/-- Every instance has at most one solution with coefficients at most `B` in `s` and `B'` in `e`. -/
@[expose] def OneSmall (B B' : ℕ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) : Prop :=
  ∀ s e s' e', MLWE.sample A s e = MLWE.sample A s' e' → CoefLe B (rows s) → CoefLe B' (rows e) → CoefLe B (rows s') →
    CoefLe B' (rows e') → s = s' ∧ e = e'

private theorem CoefLe.sub {B : ℕ} {x y : Fin k → Negacyclic ℤ n} (hx : CoefLe B (rows x))
    (hy : CoefLe B (rows y)) (i j) :
    |((x - y) i).coefficients j| ≤ 2 * B := by
  rw [Pi.sub_apply, map_sub, two_mul]
  exact (abs_sub ..).trans (add_le_add (hx i j) (hy i j))

/-- The difference of two small solutions is a small element `(x, y)` of `Λ_A` with `x ≠ 0`. -/
private theorem exists_of_not_oneSmall {B B' : ℕ} {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} (hq : 2 * B' < q)
    (h : ¬OneSmall B B' A) :
    ∃ z ∈ qary A,
      z ∘ Sum.inl ≠ 0 ∧ ∀ i j, |(z i).coefficients j| ≤ 2 * (Sum.elim (fun _ => B) (fun _ => B') i : ℕ) := by
  simp only [OneSmall, not_forall] at h
  obtain ⟨s, e, s', e', same, hs, he, hs', he', ne⟩ := h
  have mem : reduceVector q (e' - e) = A.mulVec (reduceVector q (s - s')) := by
    change Negacyclic.reduceVectorHom q _ = A.mulVec (Negacyclic.reduceVectorHom q _)
    rw [map_sub, map_sub, Matrix.mulVec_sub, sub_eq_sub_iff_add_eq_add, add_comm]
    exact same.symm
  refine ⟨Sum.elim (s - s') (e' - e), mem, sub_ne_zero.2 ?_, Sum.forall.2 ⟨hs.sub hs', he'.sub he⟩⟩
  rintro rfl
  refine ne ⟨rfl, funext fun i => Negacyclic.coefficients_injective (funext fun j => ?_)⟩
  have congruent : (reduceVector q e i).coefficients j = (reduceVector q e' i).coefficients j := by
    rw [add_left_cancel same]
  simp only [reduceVector, Negacyclic.coefficients_reduce, ZMod.intCast_eq_intCast_iff_dvd_sub] at congruent
  have small : |(e' i).coefficients j - (e i).coefficients j| ≤ 2 * B' := by simpa using he'.sub he i j
  exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd congruent (by omega))).symm

private theorem absNorm_idealOf_le {s : Fin d → Negacyclic ℤ (2 ^ a)} (hs : s ≠ 0) {b : ℕ}
    (hb : ∀ i j, |(s i).coefficients j| ≤ b) : (absNorm (idealOf q s) : ℝ) ≤ (b * √(2 ^ a : ℕ)) ^ 2 ^ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have mem : s i ∈ idealOf q s := mem_sup_left (subset_span ⟨i, rfl⟩)
  have ne : idealOf q s ≠ ⊥ := fun e => hi (by simpa [e] using mem)
  have lattice := isModLat_idealLat ne
  rw [← covol_idealLat ne, ← lattice.isLat.nd_pow, lattice.rk_eq, one_mul]
  exact pow_le_pow_left₀ lattice.isLat.nd_pos.le (nd_idealOf_le hs fun i j => mod_cast hb i j) _

/-- A fixed `(x, y)` with `x ≠ 0` small lies in `Λ_A` with small probability. -/
private theorem prob_mem_qary_le [NeZero q] {z : Fin d ⊕ Fin m → Negacyclic ℤ (2 ^ a)} (hz : z ∘ Sum.inl ≠ 0) {b : ℕ}
    (hb : ∀ i j, |(z (.inl i)).coefficients j| ≤ b) :
    (unif _).real {A | z ∈ qary (q := q) A} ≤ ((b * √(2 ^ a : ℕ) / q : ℝ) ^ m) ^ 2 ^ a := by
  rw [prob_mem_qary, pow_right_comm, div_pow _ _ (2 ^ a)]
  split_ifs
  · gcongr
    exact absNorm_idealOf_le hz hb
  · positivity

/-- Proof of Lemma 12.13. -/
theorem prob_not_oneSmall {B B' : ℕ} [NeZero q] (hq : 2 * B' < q) :
    (unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | ¬OneSmall B B' A} ≤
      ((4 * B + 1) ^ d * (2 * B * (4 * B' + 1) * √(2 ^ a : ℕ) / q) ^ m) ^ 2 ^ a := by
  let bound : Fin d ⊕ Fin m → ℕ := Sum.elim (fun _ => B) fun _ => B'
  let box : Finset (Fin d ⊕ Fin m → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun i => Fintype.piFinset fun _ => Icc (-(2 * bound i : ℤ)) (2 * bound i)
  let z (v : Fin d ⊕ Fin m → Fin (2 ^ a) → ℤ) (i) : Negacyclic ℤ (2 ^ a) := ofCoefficients (v i)
  have mem_box {v} : v ∈ box ↔ ∀ i j, |v i j| ≤ 2 * bound i := by
    simp only [box, Fintype.mem_piFinset, mem_Icc, ← abs_le]
  have card_box : (#box : ℝ) = ((4 * B + 1) ^ d * (4 * B' + 1) ^ m) ^ 2 ^ a := by
    have length (x : ℕ) : (2 * x + 1 - -(2 * x) : ℤ).toNat = 4 * x + 1 := by omega
    simp only [box, Fintype.card_piFinset, Int.card_Icc, length]
    simp [bound, mul_pow, ← pow_mul, mul_comm]
  have cover : {A | ¬OneSmall B B' A} ⊆ ⋃ v ∈ box.filter (z · ∘ Sum.inl ≠ 0), {A | z v ∈ qary (q := q) A} := by
    intro A hA
    obtain ⟨w, mem, ne, small⟩ := exists_of_not_oneSmall hq hA
    obtain ⟨v, rfl⟩ : ∃ v, z v = w :=
      ⟨fun i => (w i).coefficients, funext fun _ => Negacyclic.ofCoefficients_coefficients _⟩
    exact Set.mem_biUnion (mem_coe.2 (mem_filter.2 ⟨mem_box.2 (by simpa [z, bound] using small), ne⟩)) mem
  calc _ ≤ (unif _).real (⋃ v ∈ box.filter (z · ∘ Sum.inl ≠ 0), {A | z v ∈ qary (q := q) A}) :=
        measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ v ∈ box.filter (z · ∘ Sum.inl ≠ 0), (unif _).real {A | z v ∈ qary (q := q) A} :=
        measureReal_biUnion_finset_le ..
    _ ≤ ∑ v ∈ box.filter (z · ∘ Sum.inl ≠ 0), (((2 * B : ℕ) * √(2 ^ a : ℕ) / q : ℝ) ^ m) ^ 2 ^ a := by
        gcongr with v hv
        obtain ⟨small, ne⟩ := mem_filter.1 hv
        exact prob_mem_qary_le ne fun i j => by simpa [z, bound] using mem_box.1 small (.inl i) j
    _ ≤ #box * (((2 * B : ℕ) * √(2 ^ a : ℕ) / q : ℝ) ^ m) ^ 2 ^ a := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact filter_subset ..
    _ = _ := by
        rw [card_box, ← mul_pow, mul_assoc, ← mul_pow]
        push_cast
        ring_nf

/-! ### The text after Lemma 12.13 -/

section

variable {F : Family} {χ : ZMod q → ℤ}

private theorem xi_le (mem : F.Member a χ) {c : ℕ} (h : 2 * F.Bs * (4 * F.Bs + 1) * (4 * F.Be + 1) ≤ c * F.ratio) :
    F.xi (2 ^ a) q ≤ c / √(2 ^ a : ℕ) := by
  rw [Family.xi, div_le_div_iff₀ (mod_cast mem.prime.pos) (by positivity), mul_assoc,
    Real.mul_self_sqrt (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ h).trans ((mul_assoc ..).trans_le (Nat.mul_le_mul_left c mem.ratio))

/-- PAPER. After Lemma 12.13, first item: for ML-KEM `B_s ≤ 3`, `B_e ≤ 2 + 2` and `q ≥ 13 n`; so `ξ ≤ 102/√n`. -/
theorem xi_le_kem (hF : F ∈ families.take 6) (mem : F.Member a χ) :
    (F.Bs ≤ 3 ∧ F.Be ≤ 2 + 2 ∧ F.ratio = 13) ∧ F.xi (2 ^ a) q ≤ 102 / √(2 ^ a : ℕ) := by
  have ⟨secret, error, ratio⟩ : F.Bs ≤ 3 ∧ F.Be ≤ 2 + 2 ∧ F.ratio = 13 := by
    simp only [families, List.take, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [kemKey, kemCipher]
  refine ⟨⟨secret, error, ratio⟩, xi_le mem (c := 102) ?_⟩
  calc _ ≤ 2 * 3 * (4 * 3 + 1) * (4 * (2 + 2) + 1) := by gcongr
    _ ≤ _ := by norm_num [ratio]

/-- PAPER. After Lemma 12.13, second item: for ML-DSA `B_s ≤ 4`, `B_e = B_s + 2^12` and `q ≥ 32736 n`; so `ξ ≤
69/√n`. -/
theorem xi_le_dsa (hF : F ∈ families.drop 6) (mem : F.Member a χ) :
    (F.Bs ≤ 4 ∧ F.Be = F.Bs + 2 ^ 12 ∧ F.ratio = 32736) ∧ F.xi (2 ^ a) q ≤ 69 / √(2 ^ a : ℕ) := by
  have ⟨secret, error, ratio⟩ : F.Bs ≤ 4 ∧ F.Be = F.Bs + 2 ^ 12 ∧ F.ratio = 32736 := by
    simp only [families, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl <;> norm_num [dsaKey]
  refine ⟨⟨secret, error, ratio⟩, xi_le mem (c := 69) ?_⟩
  rw [error]
  calc _ ≤ 2 * 4 * (4 * 4 + 1) * (4 * (4 + 2 ^ 12) + 1) := by gcongr
    _ ≤ _ := by norm_num [ratio]

private theorem numbers_of_mem (hF : F ∈ families) : 2 * F.Be < F.ratio * 2 ^ 8 ∧ 1 ≤ F.d ∧ F.d ≤ F.m := by
  simp only [families, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [kemKey, kemCipher, dsaKey]

/-- PAPER. After Lemma 12.13: in both cases `2 B_e < q`. -/
theorem two_mul_lt (hF : F ∈ families) (mem : F.Member a χ) : 2 * F.Be < q :=
  (numbers_of_mem hF).1.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos mem.degree)).trans mem.ratio)

/-- PAPER. After Lemma 12.13: the bound in the lemma is at most `ξ^(m n)`, as `d ≤ m`. -/
theorem bound_le_xi_pow (hF : F ∈ families) (n q : ℕ) :
    ((4 * F.Bs + 1) ^ F.d * (2 * F.Bs * (4 * F.Be + 1) * √n / q) ^ F.m) ^ n ≤ F.xi n q ^ (F.m * n) := by
  rw [pow_mul]
  gcongr ?_ ^ _
  calc _ ≤ (4 * F.Bs + 1 : ℝ) ^ F.m * (2 * F.Bs * (4 * F.Be + 1) * √n / q) ^ F.m := by
        gcongr
        exacts [by linarith [F.Bs.cast_nonneg (α := ℝ)], (numbers_of_mem hF).2.2]
    _ = _ := by
        rw [← mul_pow, Family.xi]
        ring

/-- PAPER. After Lemma 12.13: for large `n` we have `ξ ≤ 1/2`, and hence `ξ^(m n) ≤ 2^(-n)`. -/
theorem xi_le_half (hF : F ∈ families) (mem : F.Member a χ) (ha : 16 ≤ a) :
    F.xi (2 ^ a) q ≤ 1 / 2 ∧ F.xi (2 ^ a) q ^ (F.m * 2 ^ a) ≤ (1 / 2) ^ 2 ^ a := by
  have root_large : (204 : ℝ) ≤ √(2 ^ a : ℕ) :=
    Real.le_sqrt_of_sq_le (mod_cast (Nat.pow_le_pow_right two_pos ha).trans' (by norm_num))
  have both : F.xi (2 ^ a) q ≤ 102 / √(2 ^ a : ℕ) := by
    rcases List.mem_append.1 ((List.take_append_drop 6 families).symm ▸ hF) with kem | dsa
    · exact (xi_le_kem kem mem).2
    · exact (xi_le_dsa dsa mem).2.trans (by gcongr; norm_num)
  have half : F.xi (2 ^ a) q ≤ 1 / 2 := both.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have samples : 1 ≤ F.m := (numbers_of_mem hF).2.1.trans (numbers_of_mem hF).2.2
  refine ⟨half, ?_⟩
  calc _ ≤ (1 / 2 : ℝ) ^ (F.m * 2 ^ a) := pow_le_pow_left₀ (by unfold Family.xi; positivity) half _
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left _ samples)

/-- In the families small solutions are unique, except with probability `2^(-n)` over `A`. -/
theorem prob_not_oneSmall_le [NeZero q] (hF : F ∈ families) (mem : F.Member a χ) (ha : 16 ≤ a) :
    (unif (Matrix (Fin F.m) (Fin F.d) (NegacyclicMod (2 ^ a) q))).real {A | ¬OneSmall F.Bs F.Be A} ≤ (1 / 2) ^ 2 ^ a :=
  (prob_not_oneSmall (two_mul_lt hF mem)).trans ((bound_le_xi_pow hF ..).trans (xi_le_half hF mem ha).2)

end

end QL.KEM
