/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Programs
public import QL.P01.Lemmas.Trusted.Machine.Messages
import QL.P01.Lemmas.Trusted.Rounding
import QL.P01.Lemmas.Trusted.Descent
import QL.P01.Counts.Sizes.RankOne
import QL.P01.Data.Invariants

/-! # The algorithms of Sections 19 and 22 and of Propositions 17.9 and 21.14 on the trusted machine -/

public section

namespace QL.Part3

open Alg Machine ModuleLattices Shape

/-! ## From polynomial time between two events to a program -/

section Closing

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] (X : ι → ℕ) (x : ∀ i, α i)
  (t : ∀ i, Alg SamplingAndCoins (β i))

/-- The inputs `x i`; bounds are polynomials in the product of `X i` and the bit length. -/
@[expose, reducible] def scaled : Ctx := ⟨ι, fun i => enc (x i), fun i => X i * (2 * leafCount (x i))⟩

/-- The tree program `R` carries out the `t i` within `M ^ A`, for every bound `M` of the size in `scaled`. -/
@[expose] def Within (cs A : ℕ) (R : BinaryTree) : Prop :=
  ∀ i M, X i * (2 * leafCount (x i)) ≤ M → RunsWithin cs 0 (2 ^ 0) (M ^ A) (M ^ A) R (enc (x i)) (t i)

variable {X x t} (pos : ∀ i, 0 < X i)

include pos in
theorem poly_scaled : Poly (scaled X x) x :=
  ⟨.inp, PBd.sz.of_le fun i => (Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_mul_of_pos_left _ (pos i))⟩

theorem pbd_scaled : PBd (scaled X x) X :=
  PBd.sz.of_le fun _ => Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos (BinaryTree.size_pos _))

private theorem onInstanceOf {D K : ℕ} :
    ∀ {q : SamplingAndCoins.Query}, OnInstance D q → (InterfaceCode.q q).size ≤ K → OnInstanceOf K K q
  | .inl I, h, size =>
    have short : leafCount I ≤ K := (Nat.le_add_left ..).trans size
    have dim : I.D ≤ leafCount I.c := dim_le_leafCount I.c
    ⟨h.1, h.2.1, dim.trans (le_trans (by simp [leafCount, enc]; omega) short), short⟩
  | .inr n, h, size => onInstanceOf_of_size (D := D) (.inr n) h size

include pos

theorem exists_within {cs : ℕ} (parts : Feas (scaled X x) (fun _ => baseAns (2 * cs)) t)
    (valid : ∀ i, ∃ D, (t i).Asks ⊤ (OnInstance D)) (events : ∃ E, PBd (scaled X x) E ∧ ∀ i, (t i).events gauss ≤ E i) :
    ∃ᵈ (R : BinaryTree) (A : ℕ), Within X x t cs A R := by
  obtain ⟨E, hE, events⟩ := events
  have two i : 2 ≤ X i * (2 * leafCount (x i)) :=
    (Nat.le_mul_of_pos_right 2 (BinaryTree.size_pos _)).trans (Nat.le_mul_of_pos_left _ (pos i))
  obtain ⟨R, e, run⟩ := (parts.vegas (𝒪 := fun _ => gaussian (2 * cs)) (P := ⊤) (fun _ _ _ => trivial)
    ⟨E, hE, fun i => (wp_mono_laws (gaussBits_subset _) le_rfl le_rfl).trans (events i)⟩).exists_pow one_pos two
  obtain ⟨N, hN, notes⟩ := parts.records
  obtain ⟨n, short⟩ := hN.exists_le_pow_of_large one_pos two
  refine ⟨R, e.sum + n + 1, fun i M le => ?_⟩
  have up {j} (hj : j ≤ e.sum + n + 1 := by simp only [Expo.sum]; omega) : M ^ j ≤ M ^ (e.sum + n + 1) :=
    Nat.pow_le_pow_right (two_pos.trans_le ((two i).trans le)) hj
  obtain ⟨_, valid⟩ := valid i
  refine ⟨le_trans ?_ ((pow_one M).ge.trans up), (run i M le).mono
    (mul_le_mul' one_le_quasiR (Nat.cast_le.2 up)) (le_add_right up) up up,
    fun q o => onInstanceOf (valid.of_top q o) (((run i M le).asks q o).trans up),
    fun v noted => (notes i v noted).trans ((short i).trans ((Nat.pow_le_pow_left le n).trans up))⟩
  exact ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_mul_of_pos_left _ (pos i))).trans le

/-- The constant of the statements, from that of the program on the machine and the exponent `A` for `c_s`. -/
@[expose] def computesConst (d cs A : ℕ) : ℕ := 3 * constFor d cs 0 A + 2 * A

/-- ONE program executes `R`, whatever `c_s` is. -/
theorem exists_computesBy (R : BinaryTree) : ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ cs A C, computesConst d cs A ≤ C →
    Within X x t cs A R → ∀ i, ComputesBy F.oracle cs C (X i) (x i) (t i) := by
  obtain ⟨F, d, samples⟩ := exists_samples (x := x) (u := t) (R := R) Case.feas (fun _ _ _ => id) fun _ _ => le_rfl
  refine ⟨F, d, fun cs A C hC within i b two short => ?_⟩
  obtain ⟨c, hc, exponent⟩ : ∃ c, constFor d cs 0 A ≤ c ∧ 3 * c + 2 * A ≤ C := ⟨_, le_rfl, hC⟩
  have base : 2 ≤ X i * b := two.trans (Nat.le_mul_of_pos_left _ (pos i))
  have twice : X i * (2 * b) ≤ (X i * b) ^ 2 := by nlinarith
  have up {j} (hj : 2 * j ≤ C) : (X i * (2 * b)) ^ j ≤ (X i * b) ^ C :=
    (Nat.pow_le_pow_left twice j).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) hj))
  have size : leafCount (x i) ≤ b := (leafCount_le_length_bitsOf _).trans short
  refine (samples cs 0 A c hc i _ _ (X i * (2 * b)) ⊤ (by nlinarith) (within i _ (by gcongr))
    fun _ _ => trivial).1.mono (fun _ => id) (up (by omega)) (up (by omega)) ?_
  have wide : (2 : ℝ) ≤ X i * b := mod_cast base
  have square : Real.log 2 ^ 2 ≤ 1 := by nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  calc _ ≤ (2 : ℝ) ^ (c : ℝ) * ((X i * b) ^ 2) ^ c := by
        gcongr
        · exact one_le_two
        · simpa using mul_le_of_le_one_right c.cast_nonneg square
        · exact_mod_cast twice
    _ ≤ (X i * b) ^ c * ((X i * b) ^ 2) ^ c := by rw [Real.rpow_natCast]; gcongr
    _ = (X i * b) ^ (3 * c) := by ring
    _ ≤ _ := pow_le_pow_right₀ (one_le_two.trans wide) (by omega)

end Closing

/-! ## Section 19 -/

/-- The data of Proposition 19.3. -/
structure ToRound : Type where
  (k r n : ℕ)
  S : NLat (EN k) (Fin (r + 1))
  a : MForm (EN k) (Fin (r + 1))
  c : Fin (r + 1) → EN k
  lift : (Fin (r + 1) → EN k) →ₗ[EN k] Matrix (Fin n) (Fin n) (EN k)
  A : Matrix (Fin n) (Fin n) (EN k)
  (ε m : ℝ)
  ρ : ℚ
  majorized : S.IsMajorized a
  data : S.RoundingData lift A ε m
  le : Theta0 (2 ^ k) m * ε * √a.s ≤ ρ

variable (cs : ℕ)

theorem within_rounding : ∃ᵈ (R : BinaryTree) (A : ℕ), Within 1 (fun y : ToRound => (y.S, y.a, y.c, y.lift, y.A, y.ρ))
    (fun y => y.S.rounding y.a y.lift y.A y.ρ y.c) cs A R := by
  have input := poly_scaled (X := 1) (x := fun y : ToRound => (y.S, y.a, y.c, y.lift, y.A, y.ρ)) fun _ => one_pos
  have hT := NLat.poly_T input.fst
  have hA := input.snd.snd.snd.snd.fst
  exact exists_within (fun _ => one_pos)
    (.rounding' (hT.matrix_degree fun _ => Nat.succ_pos _) hT.enum_of_matrix hA.enum_of_matrix input.fst input.snd.fst
      input.snd.snd.snd.fst hA input.snd.snd.snd.snd.snd input.snd.snd.fst (·.data.inj) (·.data.symm)
      (·.data.pos.isSymm) (.sharp (hT.matrix_degree fun _ => Nat.succ_pos _)))
    (fun y => (rounding _ _ _ _ _ _ _ _ _ _ _ y.majorized y.data y.le).1.calls)
    ⟨_, .const 4, fun y => (NLat.rounding_wp y.c y.majorized y.data y.le 1 1).trans_eq (by norm_num)⟩

section Layers

variable {Γ : Ctx} {y : Γ.ι → Layers} (hC : Poly Γ fun i => (y i).𝒮)
include hC

private theorem order : PolyLe Γ fun i => Fin (y i).l :=
  have index := hC.filtered_enum_index
  .lam index (.lam index.weaken (.fin_le Poly.var.weaken .var))

end Layers

/-- The data of Lemma 19.5 that its algorithm needs in order to end. -/
structure ToOrder extends Layers where
  B : Finset (Fin l)
  G : Matrix (Fin (n + 1)) (Fin (n + 1)) (EN k)
  given : 𝒮.Given a ρ B m

theorem within_orders : ∃ᵈ (R : BinaryTree) (A : ℕ), Within 1 (fun y : ToOrder => (y.𝒮, y.T, y.a, y.ρ, y.B, y.G))
    (fun y => y.𝒮.orders y.T y.a y.ρ y.B y.G) cs A R := by
  have input := poly_scaled (X := 1) (x := fun y : ToOrder => (y.𝒮, y.T, y.a, y.ρ, y.B, y.G)) fun _ => one_pos
  have hT := input.snd.fst
  have rounds := input.fst.filtered_enum_index.card_bd
  refine exists_within (fun _ => one_pos)
    (.orders (hT.matrix_degree fun _ => Nat.succ_pos _) (.filtered_idx hT.enum_of_matrix input.fst) (order input.fst)
      input.fst hT input.snd.snd.snd.fst (·.valid) input.snd.snd.fst (·.over.totPos.isSymm)
      (.sharp (hT.matrix_degree fun _ => Nat.succ_pos _)) input.snd.snd.snd.snd.fst input.snd.snd.snd.snd.snd)
    (fun y => ⟨_, Filtered.orders_onInstance y.over.totPos.isSymm y.given.maj fun α _ =>
      dim_le (κ := fun α => Fin (y.r α + 1)) y.k α⟩)
    ⟨_, (PBd.const 1).add (rounds.mul (.const 5)), fun y => ?_⟩
  refine (y.valid.orders_wp y.over y.given (x := 1) fun _ _ => le_rfl).trans ?_
  norm_num
  gcongr
  exact_mod_cast y.B.card_le_univ.trans_eq (Fintype.card_fin _)

/-- The same for Corollary 19.6. -/
structure ToRoot extends Layers where
  X : ℚ
  given : 𝒮.Given a ρ Finset.univ m

theorem within_squareRoot : ∃ᵈ (R : BinaryTree) (A : ℕ), Within 1 (fun y : ToRoot => (y.𝒮, y.T, y.a, y.ρ, y.X))
    (fun y => y.𝒮.sqrtStep y.T y.a y.ρ y.X) cs A R := by
  have input := poly_scaled (X := 1) (x := fun y : ToRoot => (y.𝒮, y.T, y.a, y.ρ, y.X)) fun _ => one_pos
  have hT := input.snd.fst
  have rounds := input.fst.filtered_enum_index.card_bd
  exact exists_within (fun _ => one_pos)
    (.sqrtStep (hT.matrix_degree fun _ => Nat.succ_pos _) (.filtered_idx hT.enum_of_matrix input.fst) (order input.fst)
      input.fst hT input.snd.snd.snd.fst (·.valid) input.snd.snd.fst (·.over.totPos.isSymm)
      (.sharp (hT.matrix_degree fun _ => Nat.succ_pos _)) input.snd.snd.snd.snd)
    (fun y => ⟨_, Filtered.sqrtStep_onInstance y.over.totPos.isSymm (fun α => y.given.maj α (Finset.mem_univ α))
      (dim_le y.k) y.X⟩)
    ⟨_, (PBd.const 1).add (rounds.mul (.const 5)), fun y =>
      (y.valid.sqrtStep_wp y.over y.given (x := 1) fun _ _ => le_rfl).trans_eq (by norm_num)⟩

/-- For any family of lattices of rank one; the code and the exponent do not depend on it. -/
theorem within_rankOne {I : Type} {k : I → ℕ} {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, Unique (ι i)]
    (L : ∀ i, LatData (EN (k i)) (ι i)) :
    ∃ᵈ (R : BinaryTree) (A : ℕ), Within 1 L (fun i => (L i).rankOne) cs A R := by
  have hL := poly_scaled (X := 1) (x := L) fun _ => one_pos
  have hT := LatData.poly_T hL
  have hι := hT.enum_of_matrix
  have index := hι.list_head (h := fun i => List.ne_nil_of_mem (Enumeration.complete default))
  have hk := (hT.mapp index index).en_degree
  let Δ := (scaled 1 L).ext (fun _ => ℕ) fun i n => 1 ≤ n ∧ n ≤ 2 ^ k i
  have hn : PolyU Δ fun p => p.2.1 := .of_bd .var (hk.bd.weaken.of_le fun p => p.2.2.2)
  have power : Poly Δ fun p => (L p.1).tpow p.2.1 :=
    ((LatData.poly_ideal hL.weaken).fun_map (φ := fun p : Δ.ι => (· ^ p.2.1))
      (.ideal_pow hk.weaken⁺ .var hn.weaken)).mk (hT.weaken.matrix_map (φ := fun p : Δ.ι => (· ^ p.2.1))
        (.ring_pow .var hn.weaken))
  have powers : Small (scaled 1 L) _ fun i => (L i).IsPower :=
    ((Small.nat_le hk.toPoly).mono fun _ _ => And.right).image (f := fun i n => (L i).tpow n) power
  have degree := PBdR.lat_deg hk hι (.tpow_top hk hL powers)
  exact exists_within (fun _ => one_pos) (.rankOne hk hι hL powers degree (.sharp hk))
    (fun i => ⟨_, (L i).rankOne_onInstance⟩)
    ⟨_, (PBd.seedRounds hk hι hL powers).add ((PBd.const 1).add ((PBd.const 7).mul hk.of_two_pow.bd)),
      fun i => (L i).rankOne_events.trans_eq (by norm_num)⟩

/-! ## (Square root) of Proposition 17.9 -/

/-- The data of (Square root). -/
structure Forms : Type where
  (k δ : ℕ)
  U : LatData (EN k) (Fin δ)
  ν : Shape δ
  c : ∀ α : Path ν ν, MForm (EN k) (SST α.shape)
  two_le : 2 ≤ δ
  ne : ν ≠ 0
  majorized : ∀ α, (U.weylN _).IsMajorized (c α)

theorem within_root : ∃ᵈ (R : BinaryTree) (A : ℕ), Within (fun y : Forms => (1 + y.ν.cols) ^ y.δ ^ 2)
    (fun y => (y.U, y.ν, y.c)) (fun y => Square.root y.U y.ν y.c) cs A R := by
  have pos (y : Forms) : 0 < (1 + y.ν.cols) ^ y.δ ^ 2 := by positivity
  have input := poly_scaled (x := fun y : Forms => (y.U, y.ν, y.c)) pos
  have hX := pbd_scaled (X := fun y : Forms => (1 + y.ν.cols) ^ y.δ ^ 2) (x := fun y => (y.U, y.ν, y.c))
  have hk := input.fst.lat_degree fun y => two_pos.trans_le y.two_le
  refine exists_within pos
    (.root input.snd.fst hk (hX.room_two_mul fun y => cols_pos.2 y.ne) input.fst input.snd.snd.member (·.ne)
      (·.majorized) (.sharp hk))
    (fun y => ⟨_, Square.root_asks y.majorized⟩) ⟨_, (PBd.const 1).add (hX.mul (.const 5)), fun y => ?_⟩
  refine (Square.root_events y.majorized).trans ?_
  push_cast
  gcongr
  exact_mod_cast (Nat.le_self_pow two_ne_zero _).trans (Weyl.dimV_sq_le_pow y.ν)

/-! ## Section 22 -/

end QL.Part3

namespace QL.Descent.Scene

open Shape Square

private theorem pos (x : Scene) : 0 < x.δ := x.mem.1.trans x.mem.2

private theorem one_le_ceil (x : Scene) : 1 ≤ ⌈x.P.Θ⌉₊ := Nat.one_le_ceil_iff.2 (one_pos.trans_le x.P.one_le)

private theorem le_power (x : Scene) : 1 + 2 * x.j ≤ (1 + 2 * x.j) ^ x.δ ^ 2 :=
  Nat.le_self_pow (pow_pos x.pos 2).ne' _

private theorem two_le_factor (x : Scene) : 2 ≤ x.factor :=
  le_trans (by have := x.four_le; omega) (x.le_power.trans (Nat.le_mul_of_pos_right _ x.one_le_ceil))

theorem factor_pos (x : Scene) : 0 < x.factor := two_pos.trans_le x.two_le_factor

private theorem numSk_le {n : ℕ} (x : Scene) (near : Near n (x.P.Θ ^ (1 / 4 : ℝ))) : n ≤ 4 * x.factor := by
  have one : (1 : ℝ) ≤ x.P.Θ := mod_cast x.P.one_le
  have root : (x.P.Θ : ℝ) ^ (1 / 4 : ℝ) ≤ (⌈x.P.Θ⌉₊ : ℕ) :=
    (Real.rpow_le_self_of_one_le one (by norm_num)).trans (mod_cast Nat.le_ceil _)
  have : n ≤ 4 * ⌈x.P.Θ⌉₊ := mod_cast near.le_four.trans (mul_le_mul_of_nonneg_left root zero_le_four)
  exact this.trans (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (by positivity)))

variable {Γ : Ctx} {x : Γ.ι → Scene}

/-- What is read off the data of Convention 22.3. -/
private structure Known (Γ : Ctx) (x : Γ.ι → Scene) : Prop where
  degree : PolyU Γ fun i => 2 ^ (x i).k
  rank : PolyU Γ fun i => (x i).δ
  g : Poly Γ fun i => (x i).g
  j : PolyU Γ fun i => (x i).j
  room : PBd Γ fun i => room (x i).δ (2 * (2 * (x i).j))
  theta : Poly Γ fun i => (x i).P.Θ
  signs : PBd Γ fun i => numSk (x i).P.Θ

private theorem known (data : Poly Γ fun i => (x i).data) (factor : PBd Γ fun i => (x i).factor) : Known Γ x :=
  have power := factor.of_le fun i => Nat.le_mul_of_pos_right _ (x i).one_le_ceil
  { degree := data.fst.lat_degree fun i => (x i).pos
    rank := data.fst.lat_rank
    g := data.snd.snd.fst
    j := .of_bd data.snd.snd.snd (power.of_le fun i => le_trans (by omega) (x i).le_power)
    room := power.room_two_mul fun i => by have := (x i).four_le; omega
    theta := Par.poly_Θ data.snd.fst
    signs := ((PBd.const 4).mul factor).of_le fun i => (x i).numSk_le (near_numSk (x i).P.one_le) }

private theorem Known.order (h : Known Γ x) : PolyLe Γ fun i => AlphaEven (x i).mem (2 * (x i).j) :=
  .alphaEven h.rank h.g (.un_mul (.const _) h.j) h.room

private theorem Known.pieces (h : Known Γ x) : PBd Γ fun i => Fintype.card (AlphaEven (x i).mem (2 * (x i).j)) :=
  (Idx.alphaEven h.rank h.g (.un_mul (.const _) h.j) h.room).card_bd

/-- The indices are read off the objects of Convention 21.12. -/
private theorem indices (hC : Poly Γ fun i => (x i).C) : PolyIdx₂ Γ (fun i => (x i).I)
    (fun i => SST ((x i).j • ω (x i).δ (x i).g)) fun i (α : AlphaEven (x i).mem (2 * (x i).j)) => SST α.1.nu :=
  (NLat.poly_T (Calculus.poly_L' hC)).enum_of_matrix.mk
    (.filtered_idx (NLat.poly_T (Calculus.poly_L hC)).enum_of_matrix (Calculus.poly_fil hC))

private theorem Known.rounds (h : Known Γ x) (hι : PolyEnum Γ fun i => (x i).I) :
    PBd Γ fun i => numRounds (x i).P.Θ (Fintype.card (x i).I) := (PolyU.numRounds h.theta hι.card.toPoly).bd

end QL.Descent.Scene

namespace QL.Part3

open Alg Machine Descent Descent.Scene

variable (cs : ℕ)

/-- The data of Lemma 22.18. -/
structure ToSketch : Type where
  x : Scene
  b : ℚ
  B : Matrix x.I x.I (EN x.k)
  n : ℕ
  pos : 0 < b
  lower : TotLe 0 B
  upper : TotLe B ((b : EN x.k) • x.C.L.T)
  near : Near n (x.P.Θ ^ (1 / 4 : ℝ))

theorem within_sketch : ∃ᵈ (R : BinaryTree) (A : ℕ), Within (fun y : ToSketch => y.x.factor)
    (fun y => (y.x.data, y.x.C, y.n, y.b, y.B)) (fun y => y.x.C.sketch y.n y.b y.B) cs A R := by
  have pos (y : ToSketch) := y.x.factor_pos
  have input := poly_scaled (x := fun y : ToSketch => (y.x.data, y.x.C, y.n, y.b, y.B)) pos
  have factor := pbd_scaled (X := fun y : ToSketch => y.x.factor) (x := fun y => (y.x.data, y.x.C, y.n, y.b, y.B))
  have hn := PolyU.of_bd input.snd.snd.fst (((PBd.const 4).mul factor).of_le fun y => y.x.numSk_le y.near)
  exact exists_within pos
    (.sketch (known input.fst factor).degree (indices input.snd.fst) input.snd.fst input.snd.snd.snd.fst
      input.snd.snd.snd.snd (fun y => y.lower.isSymm_of_nonneg (Classical.arbitrary _)) hn
      (hn.bd.of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self))
    (fun y => ⟨0, (y.x.C.sketch_asks y.n y.b y.B).mono fun _ e => e ▸ trivial⟩)
    ⟨_, .const 4, fun y => (y.x.valid.sketch_wp y.x.large y.pos y.lower y.upper y.near.le 1 1).trans_eq (by norm_num)⟩

/-- The data of Proposition 22.19. -/
structure ToLower : Type where
  x : Scene
  lam : ℚ
  (G Ψ K₀ : Matrix x.I x.I (EN x.k))
  as : x.Forms
  ρ : Square.AlphaEven x.mem (2 * x.j) → ℚ
  given : x.C.LowIn x.P.Θ lam G Ψ K₀ as ρ

theorem within_lowRank : ∃ᵈ (R : BinaryTree) (A : ℕ), Within (fun y : ToLower => y.x.factor)
    (fun y => (y.x.data, y.x.C, y.as, y.ρ, y.lam, y.G, y.Ψ, y.K₀))
    (fun y => y.x.C.lowRank y.x.P.Θ y.lam y.G y.Ψ y.K₀ y.as y.ρ) cs A R := by
  have pos (y : ToLower) := y.x.factor_pos
  have input := poly_scaled (x := fun y : ToLower => (y.x.data, y.x.C, y.as, y.ρ, y.lam, y.G, y.Ψ, y.K₀)) pos
  have h := known input.fst pbd_scaled
  have hz := indices input.snd.fst
  have forms := input.snd.snd.snd.snd.snd
  refine exists_within pos
    (.lowRank h.degree hz input.snd.fst h.order h.theta h.signs input.snd.snd.fst (·.x.valid)
      input.snd.snd.snd.snd.fst forms.fst forms.snd.fst forms.snd.snd input.snd.snd.snd.fst (·.given)
      (.sharp h.degree))
    (fun y => ⟨_, y.given.lowRank_asks y.x.valid (Input.dimLe_of y.x.mem y.x.le)⟩)
    ⟨_, (((PBd.const 2).add ((PBd.const 3).mul (h.rounds hz.snd.idx_ι))).add ((PBd.const 3).mul h.pieces)).mul
      (.const 2), fun y => (y.given.lowRank_wp y.x.valid y.x.large (x := 1) fun _ => le_rfl).trans ?_⟩
  grw [Finset.card_le_univ, one_add_one_eq_two]
  exact_mod_cast le_rfl

/-- The data of Proposition 22.6. -/
structure ToQuadric : Type where
  x : Scene
  c : MForm (EN x.k) x.I
  as : x.Forms
  given : x.C.StepIn x.P.Θ c as

theorem within_quadric : ∃ᵈ (R : BinaryTree) (A : ℕ), Within (fun y : ToQuadric => y.x.factor)
    (fun y => (y.x.data, y.x.C, y.as, y.c)) (fun y => y.x.C.quadric y.x.P.Θ (lamRoot y.x.P.Θ y.c) y.c y.as) cs A R := by
  have pos (y : ToQuadric) := y.x.factor_pos
  have input := poly_scaled (x := fun y : ToQuadric => (y.x.data, y.x.C, y.as, y.c)) pos
  have h := known input.fst pbd_scaled
  have hz := indices input.snd.fst
  have hΘ := h.theta
  have hc := input.snd.snd.snd
  exact exists_within pos
    (.quadric h.degree hz input.snd.fst h.order hΘ h.signs input.snd.snd.fst (·.x.valid) hc (by poly) (·.x.large)
      (·.given) (.sharp h.degree))
    (fun y => ⟨_, y.given.quadric_asks y.x.valid y.x.large (Input.dimLe_of y.x.mem y.x.le)⟩)
    ⟨_, (((PBd.const 5).add ((PBd.const 3).mul (h.rounds hz.snd.idx_ι))).add ((PBd.const 3).mul h.pieces)).mul
      (.const 2), fun y => (y.given.quadric_wp y.x.valid y.x.large (x := 1) fun _ => le_rfl).trans_eq (by norm_num)⟩

/-- The data of (Improvement). -/
structure ToDescend : Type where
  x : Scene
  c : MForm (EN x.k) x.I
  as : ∀ α : Pset x.δ x.g x.j, MForm (EN x.k) (SST (nuOf x.g (2 * x.j) α.1))
  y : ℚ
  input : Input x.U x.D x.g x.j c as y

namespace ToDescend

/-- What the program is given. -/
noncomputable abbrev data (z : ToDescend) := (z.x.data, z.c, z.as, z.y)

/-- What it executes. -/
noncomputable abbrev text (z : ToDescend) := descentOn z.x.U z.x.P z.x.g z.x.j z.c z.as z.y

/-- What a program is given that computes `Θ` and `a₀`. -/
noncomputable abbrev told (z : ToDescend) := (z.x.told, z.c, z.as, z.y)

section
variable {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (z : ι → ToDescend) (given : ∀ i, α i)

/-- The inputs `given i`, from which the improvement procedure is to be executed on `z i`. -/
noncomputable abbrev inputs : Ctx := ⟨ι, fun i => enc (given i), fun i => (z i).x.factor * leafCount (given i)⟩

theorem poly_given : Poly (inputs z given) given :=
  ⟨.inp, PBd.sz.of_le fun i => Nat.le_mul_of_pos_left _ (z i).x.factor_pos⟩

variable {z given} (poly_data : Poly (inputs z given) fun i => (z i).data)
include poly_data

private theorem knows : Scene.Known (inputs z given) fun i => (z i).x :=
  known poly_data.fst (PBd.sz.of_le fun _ => Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))

private theorem feas (ca : ℕ) :
    Feas (inputs z given) (fun i => (both cs ca (z i).x.k (z i).x.P.a₀).ans) fun i => (z i).text := by
  have forms := poly_data.snd
  have knows := knows poly_data
  have parts : Feas (inputs z given) (fun i => twoAns (2 * cs) ca (z i).x.P.a₀) fun i => (z i).text :=
    Feas.descentOn (Γ := inputs z given) (c := fun i => (z i).c) (a := fun i => (z i).as) (x := fun i => (z i).y)
      knows.degree knows.rank knows.g knows.j knows.room poly_data.fst.fst poly_data.fst.snd.fst knows.signs forms.fst
      forms.snd.fst forms.snd.snd (fun i => (z i).x.numbers) (fun i => (z i).input) (.sharp knows.degree)
  exact parts

private theorem events (ca : ℕ) :
    ∃ E, PBd (inputs z given) E ∧ ∀ i, (z i).text.events (both cs ca (z i).x.k (z i).x.P.a₀).laws ≤ E i := by
  have hι := (MForm.poly_φ poly_data.snd.fst).enum_of_matrix
  have knows := knows poly_data
  obtain ⟨n, hn, le⟩ :=
    (PLog.ratCast (MForm.poly_s poly_data.snd.fst)).sub (PLog.ratCast poly_data.snd.snd.snd)
  refine ⟨_, ((PBd.const 2).add hn).mul (((((PBd.const 6).add ((PBd.const 3).mul (knows.rounds hι))).add
    ((PBd.const 3).mul knows.pieces)).add ((PBd.const 32).mul hι.card_bd)).mul (.const 2)), fun i => ?_⟩
  have steps : ENNReal.ofReal (2 + max 0 ((z i).c.logBound - Real.log (z i).y)) ≤ (2 + n i : ℕ) :=
    ENNReal.ofReal_le_natCast.2 (by
      push_cast
      exact add_le_add_right (max_le (n i).cast_nonneg ((le_abs_self _).trans (le i))) 2)
  refine (wp_mono_laws (L' := gaussTwo (z i).x.P.a₀) (fun | .inl q => gaussBits_subset _ q | .inr _ => le_rfl)
    le_rfl le_rfl).trans (((z i).input.descentOn_wp (z i).x.numbers (y := 1) fun _ => le_rfl).trans ?_)
  grw [steps, one_add_one_eq_two, dimV_eq_card]
  exact_mod_cast le_rfl

variable (z given)
omit poly_data

/-- The tree program `R` carries out the improvement procedure on these inputs over a rank-two oracle. -/
@[expose] def Runs (R : BinaryTree) (cs ca A : ℕ) : Prop :=
  AllRunTwo (fun i => (z i).x.P.a₀) (fun i => (z i).x.factor) given (fun i => (z i).text) R cs ca A

variable {z given}

private theorem exists_runs (poly_data : Poly (inputs z given) fun i => (z i).data) (ca : ℕ) (short : ShortAnswers ca) :
    ∃ᵈ (R : BinaryTree) (A : ℕ), Runs z given R cs ca A :=
  have ⟨R, A, runs⟩ := exists_allRunTwo (cs := cs) (x := given) (fun i => (z i).x.two_le_factor)
    (fun i => (z i).x.numbers.a₀) short
    ((feas cs poly_data ca).vegas (P := ⊤) (fun _ _ _ => trivial) (events cs poly_data ca))
  ⟨R, A, runs A le_rfl⟩

/-- ONE program executes `R`, whatever `c_s` is. -/
private theorem exists_consults (R : BinaryTree) : ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ cs ca A, ShortAnswers ca →
    Runs z given R cs ca A → (∀ ca' ≥ ca, ∃ A', Runs z given R cs ca' A') → ∀ i β, bitSize (given i) ≤ β →
      let b := ((z i).x.factor * β) ^ ModuleLattices.constFor d (cs + ca) 0 A
      Consults F.oracle cs (z i).x.P.a₀ (given i) (z i).text ((z i).x.C.DescentOut (z i).x.P (z i).y)
        (2 ^ (z i).x.k * (1 + 2 * (z i).x.D) ^ ((z i).x.δ * ((z i).x.δ - 1) / 2)) b b b := by
  have spaced (z : ToDescend) : ∃ cnt r, Spaced ⊤ cnt r z.text :=
    ⟨_, _, z.input.descentOn_eq ▸ (Square.plain_calculusText z.x.U z.input.mem).spaced_bind
      (Calculus.descent_spaced (under := .of z.x.U) z.input.valid (z.input.large z.x.numbers) z.input.maj
        z.input.onEven z.input.pos (Nat.le_ceil _))⟩
  obtain ⟨F, d, consults⟩ := Part3.exists_consults (x := given) R (fun i => (z i).x.two_le_factor)
    (fun i => (z i).x.numbers.a₀) (fun i => ((z i).input.descentOn_asks (z i).x.numbers).mono fun
      | .inl _ => id
      | .inr _ => fun _ => trivial) fun i => spaced (z i)
  exact ⟨F, d, fun cs ca A short runs longer i β hβ =>
    consults cs ca A _ short runs longer le_rfl i β _ hβ ((z i).input.descentOn_sure (z i).x.numbers)⟩

end

/-- The numbers `Θ` and `a₀` are computed from `D`. -/
theorem poly_told : Poly (inputs (Subtype.val : {z : ToDescend // z.x.Computed} → _) fun z => z.1.told)
    fun z => z.1.data := by
  have told := poly_given (Subtype.val : {z : ToDescend // z.x.Computed} → _) fun z => z.1.told
  have degree := (told.fst.fst.lat_degree fun z => z.1.x.pos).toPoly
  have theta := Poly.num_thetaOf degree told.fst.fst.lat_rank told.fst.snd.fst fun z =>
    ⟨Nat.one_le_two_pow, Nat.lt_of_le_of_lt z.1.x.mem.1 z.1.x.mem.2, z.1.x.four_le.trans z.1.x.le⟩
  have numbers : Poly _ fun z : {z : ToDescend // z.x.Computed} => z.1.x.P :=
    (theta.rat_natCast.mk (Poly.num_a0 degree fun _ => Nat.one_le_two_pow)).of_enc fun z => by
      rw [← z.2.1, ← z.2.2]
      rfl
  exact (told.fst.fst.mk (numbers.mk told.fst.snd.snd)).mk told.snd

end ToDescend

/-- The tree program `R` carries out the improvement procedure over a rank-two oracle. -/
@[expose] def DescentRuns : BinaryTree → ℕ → ℕ → ℕ → Prop := ToDescend.Runs id ToDescend.data

theorem exists_descentRuns (ca : ℕ) (short : ShortAnswers ca) : ∃ᵈ (R : BinaryTree) (A : ℕ), DescentRuns R cs ca A :=
  ToDescend.exists_runs cs (ToDescend.poly_given ..) ca short

/-- ONE program executes `R`, whatever `c_s` is. -/
theorem exists_descentBy (R : BinaryTree) : ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ cs ca A, ShortAnswers ca →
    DescentRuns R cs ca A → (∀ ca' ≥ ca, ∃ A', DescentRuns R cs ca' A') →
      DescentBy F.oracle cs (ModuleLattices.constFor d (cs + ca) 0 A) :=
  have ⟨F, d, consults⟩ := ToDescend.exists_consults (z := id) (given := ToDescend.data) R
  ⟨F, d, fun cs ca A short runs longer x c as y β input => consults cs ca A short runs longer ⟨x, c, as, y, input⟩ β⟩

/-- The same for a program that computes `Θ` and `a₀`. -/
@[expose] def DescentToldRuns : BinaryTree → ℕ → ℕ → ℕ → Prop :=
  ToDescend.Runs (Subtype.val : {z : ToDescend // z.x.Computed} → _) fun z => z.1.told

theorem exists_descentToldRuns (ca : ℕ) (short : ShortAnswers ca) :
    ∃ᵈ (R : BinaryTree) (A : ℕ), DescentToldRuns R cs ca A :=
  ToDescend.exists_runs cs ToDescend.poly_told ca short

theorem exists_descentToldBy (R : BinaryTree) : ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ cs ca A, ShortAnswers ca →
    DescentToldRuns R cs ca A → (∀ ca' ≥ ca, ∃ A', DescentToldRuns R cs ca' A') →
      DescentToldBy F.oracle cs (ModuleLattices.constFor d (cs + ca) 0 A) :=
  have ⟨F, d, consults⟩ := ToDescend.exists_consults (z := (Subtype.val : {z : ToDescend // z.x.Computed} → _))
    (given := fun z => z.1.told) R
  ⟨F, d, fun cs ca A short runs longer x c as y β computed input =>
    consults cs ca A short runs longer ⟨⟨x, c, as, y, input⟩, computed⟩ β⟩

end QL.Part3
