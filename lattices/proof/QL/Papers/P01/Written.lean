/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Weyl
public import QL.Papers.P01.Sampling
public import QL.Papers.P01.Hermite
import QL.P01.Approx.Output
public import QL.Algo.Lattice.Rat.Gram
public import QL.P01.Weyl.Tab
public import QL.P01.Zero.Trusted.Facts

/-! # Written lattices over `𝓞_N` and the outputs of Approx: from the data of the library to those of `PaperDefs` -/

public section

namespace QL.P01

open NumberField Module Matrix Common

/-- Inputs and outputs may be replaced by objects with the same strings. -/
theorem _root_.QL.Common.SolvesByLetters.recode {I α α' β β' : Type} {O : I → Type} [Enc I] [∀ y, Enc (O y)] [Enc α]
    [Enc α'] [Enc β] [Enc β'] {P} {x : α} {x' : α'} {L L' : OracleClass I O} {u ok N} {good : β → Prop}
    {good' : β' → Prop} (h : SolvesByLetters P x L L' u ok good N) (input : enc x = enc x')
    (output : ∀ y, good y → ∃ y', enc y' = enc y ∧ good' y') : SolvesByLetters P x' L L' u ok good' N := by
  have words : wordsOf x' = wordsOf x := congrArg (fun v : BinaryTree => wordsOf v) input.symm
  refine ⟨h.classical, h.sure.imp fun b sure 𝒪 T m r hr kept => ?_, fun K => words ▸ h.steps K⟩
  refine (sure 𝒪 T m r (words ▸ hr) kept).imp_right fun ends halted => (ends halted).imp_right ?_
  rintro ⟨y, fine, short, spelt⟩
  obtain ⟨y', same, fine'⟩ := output y fine
  have bits : bitsOf y' = bitsOf y := by simp only [bitsOf, same]
  exact ⟨y', fine', by rwa [bitSize, bits], by simpa only [bitSize, Says, bits] using spelt⟩

theorem WithSamplingOracle.recode {α α' β β' : Type} [Enc α] [Enc α'] [Enc β] [Enc β'] {P c D B T} {x : α} {x' : α'}
    {good : β → Prop} {good' : β' → Prop} (h : WithSamplingOracle P c x good D B T) (input : enc x = enc x')
    (output : ∀ y, good y → ∃ y', enc y' = enc y ∧ good' y') : WithSamplingOracle P c x' good' D B T :=
  have words : wordsOf x' = wordsOf x := congrArg (fun t : BinaryTree => wordsOf t) input.symm
  ⟨h.classical, words ▸ h.sure.imp fun _ sure 𝒪 T r hr kept => (sure 𝒪 T r hr kept).imp_right fun ends halted =>
    have ⟨y, fine, spelt⟩ := ends halted; have ⟨y', same, fine'⟩ := output y fine
    ⟨y', fine', by simpa only [Says, bitsOf, same] using spelt⟩, words ▸ h.steps⟩

theorem enc_fun_congr {ι : Type} {β γ : ι → Type} [Enumeration ι] [Enc ι] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
    {f : ∀ i, β i} {g : ∀ i, γ i} (h : ∀ i, enc (f i) = enc (g i)) : enc f = enc g := by
  change enc (List.map (fun i => (⟨i, f i⟩ : Σ i, β i)) _) = enc (List.map (fun i => (⟨i, g i⟩ : Σ i, γ i)) _)
  induction (Enumeration.list : List ι) with
  | nil => rfl
  | cons i l ih => exact congrArg₂ BinaryTree.cons (congrArg (BinaryTree.cons _) (h i)) ih

private theorem enc_map_of_enc {α β : Type} [Enc α] [Enc β] {f : α → β} {l : List α} (h : ∀ a, enc (f a) = enc a) :
    enc (l.map f) = enc l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg₂ BinaryTree.cons (h a) ih

private theorem getElem?_sigma {α β : Type} (l : List α) (l' : List β) (a : ℕ) {b : ℕ} (hb : b < l'.length) :
    (l.sigma fun _ => l')[a * l'.length + b]? = l[a]?.map fun x => ⟨x, l'[b]⟩ := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    obtain _ | a := a
    · simp [List.getElem?_append_left, hb]
    · rw [List.sigma_cons, List.getElem?_append_right (by simp [Nat.succ_mul]; omega), List.length_map,
        show (a + 1) * l'.length + b - l'.length = a * l'.length + b by rw [Nat.succ_mul]; omega, ih]
      rfl

private theorem position {δ N : ℕ} {n : Fin δ → ℕ} (hn : ∀ i, n i = N) (p : Σ i, Fin (n i)) :
    ((Enumeration.equiv (Σ i, Fin (n i))).symm p : ℕ) = p.1 * N + p.2 := by
  obtain rfl : n = fun _ => N := funext hn
  have found := getElem?_sigma (List.finRange δ) (List.finRange N) p.1 (b := p.2) (by simp)
  simp only [List.length_finRange, List.getElem?_eq_getElem (l := List.finRange δ) (i := p.1) (by simp),
    List.getElem_finRange, Option.map_some] at found
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 found
  have at_position : Enumeration.equiv (Σ _ : Fin δ, Fin N) ⟨p.1 * N + p.2, lt⟩ = p := e
  exact congrArg Fin.val ((Equiv.symm_apply_eq _).2 at_position.symm)

variable {k δ : ℕ} {x : WrittenLattice (2 ^ k) δ} {U : HermitianLattice (EN k) (Fin δ)}

private theorem coord_symm (c : Fin (2 ^ k) → ℚ) : coord ((thetaBasis k).equivFun.symm c) = c :=
  (thetaBasis k).equivFun.apply_symm_apply c

private theorem idealVector_eq (i j) :
    idealVector (thetaBasis k) x i j = zDiv (EN k) (x.1 i).1 ((x.1 i).2 j) :=
  congrArg (thetaBasis k).equivFun.symm (funext fun _ => div_eq_inv_mul ..)

private theorem integral_iff {𝔞 : FractionalIdealOf (EN k)} {v : Fin (2 ^ k) → EN k}
    (mem : ∀ y, y ∈ 𝔞 ↔ y ∈ Submodule.span ℤ (Set.range v)) (d : ℕ) :
    (∀ y ∈ 𝔞, IsIntegral ℤ (d * y)) ↔ ∀ j, IsIntegral ℤ (d * v j) := by
  refine ⟨fun all j => all _ ((mem _).2 (Submodule.subset_span ⟨j, rfl⟩)), fun all y hy => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((mem y).1 hy)
  rw [Finset.mul_sum]
  exact .sum _ fun j _ => by rw [mul_smul_comm]; exact (all j).zsmul _

/-- An ideal whose elements are the integral combinations of the written vectors has the written encoding. -/
private theorem written_ideal {𝔞 : FractionalIdealOf (EN k)} {i} (hermite : IsHNF (x.1 i).2)
    (least : IsLeast {d : ℕ | 1 ≤ d ∧ ∀ j, IsIntegral ℤ (d * idealVector (thetaBasis k) x i j)} (x.1 i).1)
    (mem : ∀ y, y ∈ 𝔞 ↔ y ∈ Submodule.span ℤ (Set.range (idealVector (thetaBasis k) x i))) :
    ∃ e : zrk (𝔞 : Submodule (ON k) (EN k)) = 2 ^ k, enc 𝔞 = enc (x.1 i) ∧
      ∀ j, idealBasis 𝔞 j = idealVector (thetaBasis k) x i (j.cast e) := by
  have form := hermite
  have den : idealDen 𝔞 = (x.1 i).1 := (isLeast_idealDen 𝔞).unique <| by
    convert least using 4 with d
    exact integral_iff mem d
  have injective : Function.Injective (zDiv (EN k) (x.1 i).1) := zDiv_injective least.1.1
  have rows : zInt (idealDen 𝔞) ((𝔞 : Submodule (ON k) (EN k)).restrictScalars ℤ) = rowSpan (x.1 i).2 := by
    rw [den, ← Submodule.comap_map_eq_of_injective injective (rowSpan _), rowSpan, Submodule.map_span, ← Set.range_comp]
    rw [funext (idealVector_eq i)] at mem
    exact congrArg _ (Submodule.ext mem)
  have rank : zrk (𝔞 : Submodule (ON k) (EN k)) = 2 ^ k :=
    (finrank_zInt (NumberFields.fg_grp 𝔞)).symm.trans
      ((congrArg (fun P : Submodule ℤ (Fin (2 ^ k) → ℤ) => finrank ℤ P) rows).trans form.finrank_rowSpan)
  have basis {r} (e : r = 2 ^ k) : enc (hnfBasis r (rowSpan (x.1 i).2)) = enc (x.1 i).2 ∧
      ∀ j, hnfBasis r (rowSpan (x.1 i).2) j = (x.1 i).2 (j.cast e) := by
    subst e
    simp [form.hnfBasis_rowSpan]
  refine ⟨rank, ?_, fun j => ?_⟩
  · exact congrArg₂ BinaryTree.cons (congrArg enc den)
      ((congrArg (fun P => enc (hnfBasis _ P)) rows).trans (basis rank).1)
  · rw [idealVector_eq, ← (basis rank).2, ← rows, ← den]
    rfl

/-- The data of the library with the same string, lattice and `ℤ`-basis. -/
theorem IsEncodingOf.exists_data (h : IsEncodingOf (thetaBasis k) x U) : ∃ D : LatData (EN k) (Fin δ),
    D.lat = U ∧ enc D = enc x ∧ ∀ rows, D.rows rows = rows.map (rowVector (thetaBasis k) x) := by
  obtain ⟨ideals, points, over⟩ := h
  let I (i : Fin δ) : Submodule (ON k) (EN k) := U.carrierModule.comap (LinearMap.single (ON k) (fun _ => EN k) i)
  have memI i y : y ∈ I i ↔ y ∈ Submodule.span ℤ (Set.range (idealVector (thetaBasis k) x i)) :=
    (points _).trans ⟨fun all => by simpa using all i, fun hy j => by
      obtain rfl | ne := eq_or_ne j i <;> simp [*]⟩
  have fg i : (I i).FG := .of_restrictScalars ℤ ((Submodule.ext (memI i) : (I i).restrictScalars ℤ = _) ▸
    Submodule.fg_span (Set.finite_range _))
  have mem i y : y ∈ idealOf (I i) ↔ _ := (SetLike.ext_iff.1 (coe_idealOf (fg i)) y).trans (memI i y)
  choose rank string basis using fun i => written_ideal (ideals i).1 (ideals i).2 (mem i)
  let D : LatData (EN k) (Fin δ) := ⟨fun i => idealOf (I i),
    fun i => ne_zero_of_idealBasis (Fin.cast (rank i).symm 0), _, fun v => over v ▸ U.metric.posDef v⟩
  refine ⟨D, HermitianLattice.ext (Submodule.ext fun y => ?_) (Metric.ext (funext fun v => (over v).symm)),
    ?_, fun rows => ?_⟩
  · exact mem_directSumOfIdeals.trans ((forall_congr' fun i => mem i _).trans (points y).symm)
  · refine congrArg₂ BinaryTree.cons (enc_fun_congr string) (enc_fun_congr fun i => enc_fun_congr fun j => ?_)
    exact congrArg enc (coord_symm _)
  refine List.map_congr_left fun row _ => funext fun i => ?_
  rw [latticePoint_apply, ← (Enumeration.equiv D.ZIdx).symm.sum_comp, Finset.sum_apply, Fintype.sum_sigma,
    Finset.sum_eq_single i (fun j _ ne => by simp [LatData.zBasis, ne.symm]) (by simp), rowVector,
    ← (finCongr (rank i)).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have vector : D.zBasis ((Enumeration.equiv D.ZIdx).symm ⟨i, j⟩) = Pi.single i (idealBasis _ j) :=
    congrArg (fun p : D.ZIdx => (Pi.single p.1 (idealBasis _ p.2) : Fin δ → EN k)) (Equiv.apply_symm_apply ..)
  rw [vector, position (n := fun i => zrk (D.ideal i : Submodule (ON k) (EN k))) rank, Pi.smul_apply,
    Pi.single_eq_same]
  exact congrArg _ (basis i j)

/-- Non-vacuity, and the way back: every lattice of the library has an encoding. -/
theorem exists_isEncodingOf (D : LatData (EN k) (Fin δ)) :
    ∃ x : WrittenLattice (2 ^ k) δ, IsEncodingOf (thetaBasis k) x D.lat := by
  have rank i := zrk_ideal_eq (D.ne i)
  let x : WrittenLattice (2 ^ k) δ :=
    (fun i => (idealDen (D.ideal i), (idealHNF (D.ideal i)).submatrix (Fin.cast (rank i).symm) id), D.T.map coord)
  have spans i y : y ∈ D.ideal i ↔ y ∈ Submodule.span ℤ (Set.range (idealVector (thetaBasis k) x i)) := by
    have vectors : Set.range (idealVector (thetaBasis k) x i) = Set.range (idealBasis (D.ideal i)) :=
      funext (idealVector_eq (x := x) i) ▸ (finCongr (rank i).symm).surjective.range_comp (idealBasis (D.ideal i))
    rw [vectors]
    exact (SetLike.ext_iff.1 (isBasis_zBasis (NumberFields.fg_grp (D.ideal i))).spannedLattice_eq y).symm
  refine ⟨x, fun i => ⟨?_, ?_⟩, fun y => mem_directSumOfIdeals.trans (forall_congr' fun i => spans i _), fun v => ?_⟩
  · obtain ⟨j, form⟩ := (idealHNF_spec (D.ideal i)).1.exists_with
    have again : IsHNFWith (x.1 i).2 (j ∘ Fin.cast (rank i).symm) :=
      ⟨form.mono.comp (Fin.cast_strictMono _), fun _ => form.zero _, fun _ => form.pos _,
        fun r l => form.above (r.cast (rank i).symm) (l.cast (rank i).symm)⟩
    exact again.isHNF
  · convert isLeast_idealDen (D.ideal i) using 4 with d
    exact (integral_iff (spans i) d).symm
  · exact congrArg (·.map v) (Matrix.ext fun _ _ => ((thetaBasis k).equivFun.symm_apply_apply _).symm)

/-- The coordinates of a matrix over `E_N` have its string, and give it back. -/
theorem enc_map_coord {ι κ : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ] (M : Matrix ι κ (EN k)) :
    enc (M.map coord) = enc M := enc_fun_congr fun _ => enc_fun_congr fun _ => rfl

theorem map_coord_map {ι κ : Type} (M : Matrix ι κ (EN k)) : (M.map coord).map (thetaBasis k).equivFun.symm = M :=
  Matrix.ext fun _ _ => (thetaBasis k).equivFun.symm_apply_apply _

theorem spelled_written {D : LatData (EN k) (Fin δ)} (rows : ∀ H, D.rows H = H.map (rowVector (thetaBasis k) x))
    (S : Submodule (EN k) (Fin δ → EN k)) :
    submoduleOfRows (thetaBasis k) x D.lat (D.written S) = D.lat.saturatedCut S := by
  rw [submoduleOfRows, ← rows]
  exact congrArg _ (D.read_written S)

theorem isHNFBasis_written {D : LatData (EN k) (Fin δ)}
    (rows : ∀ H, D.rows H = H.map (rowVector (thetaBasis k) x)) (S : Submodule (EN k) (Fin δ → EN k)) :
    IsHNFBasis (thetaBasis k) x D.lat (D.written S) := by
  have card : Enumeration.card D.ZIdx = δ * 2 ^ k := by
    rw [← Fintype.card_fin (Enumeration.card _), Fintype.card_congr (Enumeration.equiv _), Fintype.card_sigma]
    exact (Finset.sum_congr rfl fun i _ => (Fintype.card_fin _).trans (zrk_ideal_eq (D.ne i))).trans (by simp)
  have hermite {r n} (e : n = δ * 2 ^ k) (H : Matrix (Fin r) (Fin n) ℤ) (form : IsHNF H) :
      ∃ H' : Matrix (Fin r) (Fin (δ * 2 ^ k)) ℤ, IsHNF H' ∧
        (List.ofFn fun i => List.ofFn (H i)) = .ofFn fun i => .ofFn (H' i) := by
    subst e
    exact ⟨H, form, rfl⟩
  obtain ⟨H, form, listed⟩ := hermite card _ (LatData.relHNF_spec (D.lat.saturatedCut S)).1
  refine ⟨⟨_, H, form, listed⟩, ?_⟩
  rw [Generate, spelled_written rows, ← rows, LatData.mem_rows_written]
  exact (LatData.relHNF_spec _).2.spannedLattice_eq.symm

open Classical in
/-- A form on a part of the coordinates, continued by zero. -/
theorem dot_extend {ι F : Type} [Fintype ι] [Field F] {p : ι → Prop} [Fintype {i // p i}]
    (ψ : Matrix {i // p i} {i // p i} F) (y z : ι → F) :
    y ⬝ᵥ (of fun A B => if h : p A ∧ p B then ψ ⟨A, h.1⟩ ⟨B, h.2⟩ else 0) *ᵥ z =
      (fun Q => y Q.1) ⬝ᵥ ψ *ᵥ fun Q => z Q.1 := by
  have restrict (f : ι → F) (zero : ∀ i, ¬p i → f i = 0) : ∑ i, f i = ∑ Q : {i // p i}, f Q.1 :=
    (Finset.sum_subset (Finset.filter_subset p _) fun i _ out => zero i (by simpa using out)).symm.trans
      (Finset.sum_subtype _ (by simp) f)
  simp only [dotProduct, mulVec, of_apply]
  rw [restrict _ fun A out => by simp [out]]
  refine Finset.sum_congr rfl fun Q _ => congrArg _ ?_
  rw [restrict _ fun B out => by simp [out]]
  exact Finset.sum_congr rfl fun Q' _ => by rw [dite_eq_left ⟨Q.2, Q'.2⟩]

/-- On `V_ν` a form is given by its matrix in the basis `(y_Q)`, read in the coordinates `x_Q`. -/
theorem onTableaux_apply {F : Type} [Field F] [CharZero F] {ν : Shape δ} (φ : Matrix (Tab ν) (Tab ν) F)
    {y z : Tab ν → F} (hy : y ∈ V ν F) (hz : z ∈ V ν F) :
    y ⬝ᵥ onTableaux (ν := ν) ((yM ν F)ᵀ * φ * yM ν F) *ᵥ z = y ⬝ᵥ φ *ᵥ z := by
  refine (dot_extend (p := Word.Semistandard) ((yM ν F)ᵀ * φ * yM ν F) y z).trans ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, yMat_mulVec_coord hy, yMat_mulVec_coord hz]

theorem onTableaux_map {F F' : Type} [Field F] [Field F'] (v : F →+* F') {ν : Fin δ → ℕ}
    (φ : Matrix (SemistandardTableau ν) (SemistandardTableau ν) F) : (onTableaux φ).map v = onTableaux (φ.map v) :=
  Matrix.ext fun A B => by simp only [onTableaux, map_apply, of_apply]; split_ifs <;> simp

private theorem onTableaux_isSymm {F : Type} [Field F] {ν : Fin δ → ℕ}
    {φ : Matrix (SemistandardTableau ν) (SemistandardTableau ν) F} (symm : φ.IsSymm) : (onTableaux φ).IsSymm :=
  .ext fun A B => by
  simp only [onTableaux, of_apply]
  split_ifs with h h' h'
  exacts [symm.apply .., absurd h.symm h', absurd h'.symm h, rfl]

/-- The form in the coordinates `x_Q` has the properties of the form on the Weyl module. -/
theorem onTableaux_spec {ν : Shape δ} {L : HermitianLattice (EN k) (Tab ν)} (weyl : IsWeyl ν U L)
    {φ : Matrix (Tab ν) (Tab ν) (EN k)} (integral : L.IsIntegralForm φ) :
    let ψ := onTableaux (ν := ν) ((yM ν (EN k))ᵀ * φ * yM ν (EN k))
    L.IsIntegralForm ψ ∧ ∀ v G, L.IsAtMostAt v (φ.map v) G → L.IsAtMostAt v (ψ.map v) G := by
  intro ψ
  have inside {y} (hy : y ∈ L.carrierModule) : y ∈ V ν (EN k) := (weyl.mod ▸ hy).2
  have real (v : Place (EN k)) {y} (hy : y ∈ L.fiber v) : y ⬝ᵥ ψ.map v *ᵥ y = y ⬝ᵥ φ.map v *ᵥ y := by
    have mem : y ∈ V ν ℝ := Submodule.span_le.2 (by rintro _ ⟨z, hz, rfl⟩; exact comp_mem_V v (inside hz)) hy
    have placed : ((yM ν (EN k))ᵀ * φ * yM ν (EN k)).map v = (yM ν ℝ)ᵀ * φ.map v * yM ν ℝ := by
      simp only [Matrix.map_mul, transpose_map, yM, map_map, Function.comp_def, map_intCast]
    exact (congrArg (fun M => y ⬝ᵥ M *ᵥ y) ((onTableaux_map v _).trans (congrArg onTableaux placed))).trans
      (onTableaux_apply _ mem mem)
  refine ⟨⟨?_, fun y hy z hz => ?_, fun v y hy ne => real v hy ▸ integral.pos v y hy ne⟩,
    fun v G le y hy => real v hy ▸ le y hy⟩
  · have symm : ((yM ν (EN k))ᵀ * φ * yM ν (EN k)).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, integral.symm, Matrix.mul_assoc]
    exact onTableaux_isSymm symm
  · exact onTableaux_apply φ (inside hy) (inside hz) ▸ integral.val y hy z hz

/-- An output of Approx, written by coordinates. -/
@[expose] noncomputable def writtenOutput {D : LatData (EN k) (Fin δ)} (o : Approx.Output D) :
    Approximation (2 ^ k) δ :=
  ⟨o.𝒲.map D.written, o.m, fun g => (o.φ g).map coord, o.F.map coord, o.a, fun _ => inferInstance⟩

section
variable {D : LatData (EN k) (Fin δ)} (o : Approx.Output D)

theorem enc_writtenOutput : enc (writtenOutput o) = enc o :=
  congrArg₂ BinaryTree.cons (enc_map_of_enc (α := D.Sub) fun _ => rfl) (congrArg _ (congrArg₂ BinaryTree.cons
    (enc_fun_congr fun g => enc_map_coord (o.φ g)) (congrArg (BinaryTree.cons · _) (enc_map_coord o.F))))

private theorem members_eq : {W | W ∈ o.𝒲.map D.lat.saturatedCut} = ↑(D.lat.satSet o.𝒲) := by
  classical
  exact Set.ext fun W => by simp [HermitianLattice.satSet]

theorem polygonOf_chain (bot : ⊥ ∈ o.𝒲) (top : ⊤ ∈ o.𝒲) :
    polygonOf D.lat {W | W ∈ o.𝒲.map D.lat.saturatedCut} = D.lat.polygonOf (D.lat.satSet o.𝒲) := by
  classical
  exact (congrArg (polygonOf D.lat) (members_eq o)).trans (polygonOf_coe
    (List.mem_toFinset.2 (HermitianLattice.saturatedCut_bot (M := D.lat) ▸ List.mem_map_of_mem bot))
    (List.mem_toFinset.2 (HermitianLattice.saturatedCut_top (M := D.lat) ▸ List.mem_map_of_mem top)))

variable {o} in
theorem _root_.QL.Part3.Approximates.written [Part3.Apps] {C : ℕ} {η : ℚ} (h : Part3.Approximates C D η o)
    (rows : ∀ H, D.rows H = H.map (rowVector (thetaBasis k) x)) :
    Approximates (thetaBasis k) x D.lat η C (writtenOutput o) (o.𝒲.map D.lat.saturatedCut) := by
  have step (S) : IsTerm D.lat (D.lat.saturatedCut S) ↔ Part3.IsStep D S := by
    rw [isTerm_iff, D.lat.rk_eq_card, Fintype.card_fin]
    rfl
  have form := map_coord_map o.F
  refine ⟨List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun S _ =>
      spelled_written rows S ▸ isHNFBasis_written rows S)), ?_, ?_,
    fun (W : D.lat.Saturated) term ne ne' gap => ?_,
    by simpa [writtenOutput, Part3.mSharp] using h.exponent, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact h.chain.2.2.imp fun {S S'} lt => lt_of_le_of_ne (inf_le_inf_left _ lt.le) fun e => lt.ne <| by
      rw [← HermitianLattice.span_saturatedCut (U := D.lat) S,
        show D.lat.saturatedCut S = D.lat.saturatedCut S' from Subtype.ext e, HermitianLattice.span_saturatedCut]
  · exact List.forall_mem_map.2 fun S mem => (step S).2 (h.terms S mem)
  · rw [← W.saturatedCut_span]
    refine List.mem_map_of_mem
      (h.gaps _ ((step _).1 (W.saturatedCut_span.symm ▸ term)) (fun e => ne ?_) (fun e => ne' ?_)
      (by rw [canonicalPolygon_eq] at gap; exact gap))
    all_goals rw [← W.saturatedCut_span, e]; simp [HermitianLattice.saturatedCut, HermitianLattice.intersection]
  · obtain ⟨-, φ, certificate, written⟩ := h.certificate
    replace certificate : D.lat.IsCertificate (D.lat.satSet o.𝒲) (3 / 16 * η) o.m φ := h.certificate.1 ▸ certificate
    refine ⟨fun g => onTableaux (ν := o.m • Shape.ω δ g) ((yM _ _)ᵀ * φ g * yM _ _), ?_, fun g =>
      congrArg onTableaux ((written g).symm.trans (map_coord_map (o.φ g)).symm)⟩
    refine (congrArg (IsCertificate D.lat · _ _ _) (members_eq o)).mpr
      (isCertificate_iff.2 { certificate with forms := fun g pos lt => ?_ })
    obtain ⟨L, weyl, integral, le⟩ := certificate.forms g pos lt
    exact ⟨L, weyl, (onTableaux_spec weyl integral).1, fun v => (onTableaux_spec weyl integral).2 v _ (le v)⟩
  · exact form.symm ▸ h.form
  · rw [polygonOf_chain o h.chain.1 h.chain.2.1]
    simpa [writtenOutput, roundingFactor, Theta0, sq, mul_assoc] using h.scale
  · rw [polygonOf_chain o h.chain.1 h.chain.2.1, maxSlope_eq]
    exact h.slope

end

end QL.P01
