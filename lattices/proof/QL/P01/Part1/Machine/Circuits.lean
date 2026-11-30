/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.ZModule.Subgroup
import QL.P01.LongCircuits.Sampler
public import QL.P01.Part1Summands
public import QL.P01.LongCircuits.Bridge
import QL.P01.Part1.Inputs
import QL.Data.Sizes.Rules
import QL.P01.Sieve.Group.Params
import QL.Machine.Runs.Halting
import QL.Quantum.Staged.Long.Held
import QL.Host.Rounds.Stretches
public import QL.P01.LongCircuits.Parameters
public import QL.Quantum.Long.Closings.Tiers
import QL.Data.Read.Spells

/-! # Inputs, steps and qubits; programs that execute one circuit

Theorem 1.4 (b), (d) on the trusted machine, with the printed bounds.
Each of the two theorems gives ONE program and the constants of its statement. -/

public section

namespace QL

open Matrix Alg Long Sieve Sampler Decoder Program
open Machine (length_toWords_mat)
open Crypto (toWords Word)
open scoped Function

namespace IntLat

/-! ## Inputs -/

/-- The common part of the inputs of Theorem 1.4 (b) to (d). -/
structure Inp : Type where
  m : ℕ
  (G X : Matrix (Fin m) (Fin m) ℤ)
  ε : ℚ
  hm : 1 ≤ m
  ok : IsInput G X ε

/-- The inputs of Propositions 7.5 and 38.2 (b). -/
structure DualInp : Type where
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  ε : ℚ
  hm : 1 ≤ m
  form : Matrix.PosDef G
  pos : 0 < ε
  le : ε ≤ 1 / 2

/-- The Gram matrices of integral lattices. -/
abbrev Forms : Type := {p : Σ m, Matrix (Fin m) (Fin m) ℤ // 1 ≤ p.1 ∧ Matrix.PosDef p.2}

theorem same_rank {ι : Type} {m : ι → ℕ} : Indifferent (Eq on fun i => enc (m i)) m := fun _ _ e => Enc.Injective.inj e

/-- A Gram matrix with `ok`, in words. -/
structure Gram (ok : ∀ {m}, Matrix (Fin m) (Fin m) ℤ → Prop) : Type where
  (m κ : ℕ)
  G : MatrixInMemory κ m m
  hm : 1 ≤ m
  hκ : 1 ≤ κ
  ok : ok G.mat

private theorem bits_second_le {m κ e₀ : ℕ} (hκ : 1 ≤ κ) (G : MatrixInMemory κ m m) {u : List Word}
    (part : bits (toWords G) ≤ bits u) (χ : MatrixInMemory (bits (toWords G) ^ e₀) m m) :
    bits (u ++ toWords χ) ≤ bits u + bits u ^ e₀ * bits u := by
  have entries : 64 * (m * m) ≤ bits (toWords G) := by
    rw [bits, length_toWords_mat]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hκ)
  calc _ = bits u + bits (toWords G) ^ e₀ * (64 * (m * m)) := by
        rw [bits, List.length_append, length_toWords_mat χ, Nat.mul_add, Nat.mul_left_comm, bits, bits]
    _ ≤ _ := by gcongr; exact entries.trans part

/-- The input of an algorithm `𝒜₁`: the matrix `χ` that `𝒜₀` wrote is not counted in `β`. An entry of `G` has `κ₀`
words, other numbers have `κ` words; `κ` is `κ₀`, or it is told as a third number. -/
theorem opens_second {ι : Type} {m κ₀ κ : ι → ℕ} {more : ι → List ℕ} {e₀ : ℕ} (hm : ∀ i, 1 ≤ m i) (hκ₀ : ∀ i, 1 ≤ κ₀ i)
    (few : ∀ i, more i <+: [κ i]) (hκ : PolyU (numbers fun i => m i :: κ₀ i :: more i) κ)
    (G : ∀ i, MatrixInMemory (κ₀ i) (m i) (m i)) (ε : ∀ i, RatWord (κ i) 1 1) (Sg : ∀ i, RatWord (κ i) (m i) (m i))
    (c : ∀ i, RatWord (κ i) 1 (m i)) (χ : ∀ i, MatrixInMemory (bits (toWords (G i)) ^ e₀) (m i) (m i))
    (form : ∀ i, Matrix.PosDef (G i).mat) (short : ∀ i, IsShortDual (G i).mat (χ i).mat ((12 * m i) ^ 2)) :
    let u i := toWords (G i) ++ (ε i).words ++ (Sg i).words ++ (c i).words
    let Γ := reading (fun i => m i :: κ₀ i :: more i) (fun i => u i ++ toWords (χ i)) fun i => bits (u i)
    Opens Γ (fun i => m i :: κ₀ i :: more i) (fun i => u i ++ toWords (χ i)) ∧ PolyU Γ m ∧ Poly Γ (fun i => (G i).mat) ∧
      Poly Γ (fun i => (ε i).mat 0 0) ∧ Poly Γ (fun i => (Sg i).mat) ∧ Poly Γ (fun i => (c i).mat 0) ∧
      Poly Γ fun i => (χ i).mat := by
  intro u Γ
  have rank : PolyU (numbers fun i => m i :: κ₀ i :: more i) m := numbers_par 0
  have gram : PolyU (numbers fun i => m i :: κ₀ i :: more i) κ₀ := numbers_par 1
  have below i p (mem : p ∈ more i) : p ≤ bits (u i) := by
    obtain rfl := List.mem_singleton.1 ((few i).subset mem)
    words [u]
  obtain ⟨o, down, h⟩ := opens_more (input := fun i => u i ++ toWords (χ i)) hm hκ₀
    (fun i => (few i).length_le.trans one_le_two) below (by words [u]) (by words [u]) (by words [u])
    fun size => (size.add ((size.pow e₀).mul size)).of_le fun i => bits_second_le (hκ₀ i) (G i) (by words [u]) (χ i)
  replace hm : PolyU Γ m := rank.le down
  replace hκ₀ : PolyU Γ κ₀ := gram.le down
  replace hκ : PolyU Γ κ := hκ.le down
  have width : PolyU Γ fun i => bits (toWords (G i)) ^ e₀ := by words []
  obtain ⟨h, hχ⟩ := h.mat width hm hm
  obtain ⟨h, hc⟩ := h.row hκ hm
  obtain ⟨h, hS⟩ := h.rat hκ hm hm
  obtain ⟨h, hε⟩ := h.num hκ
  have hG := h.ints hκ₀ hm hm
  exact ⟨o, hm, hG, hε, hS, hc, hχ.resize_small (Sampler.small_short hG form) short⟩

/-! ## Steps and qubits -/

/-- `T(m, β) = front m · β^C` -/
noncomputable abbrev front (m : ℕ) : ℝ := (m : ℝ) ^ (4 * Real.logb 2 m + 4 * Real.logb 2 (Real.logb 2 (4 * m)))

/-- `N(m + 1, 145 m²) + N(m, 144 m²)` (Section 7.3, first sentence) -/
noncomputable abbrev copySum (m : ℕ) : ℝ := parN (m + 1) (145 * m ^ 2) + parN m (144 * m ^ 2)

section
variable {Γ : Ctx} {m r : Γ.ι → ℕ}

/-- By the bound of Lemma 5.1 (c), which holds up to `R = 147 m²` (`parN_le_of_le`), `N(r, c m²)` is at most `front m`
times a polynomial. -/
theorem gauge_front (c : ℚ) (hm : PolyU Γ m) (hr : PolyU Γ r) (pos : ∀ i, 1 ≤ m i)
    (le : ∀ i, 1 ≤ r i ∧ r i ≤ m i + 1) (hc : 2 ≤ c ∧ c ≤ 147 := by norm_num) (same : Γ.ι → Γ.ι → Prop := ⊥)
    (blind : Indifferent same fun i => (r i, m i) := by nofun) :
    Gauge Γ (fun i => parN (r i) (c * m i ^ 2) + 1) (fun i => front (m i)) same := by
  have range i : 2 ≤ c * m i ^ 2 ∧ c * m i ^ 2 ≤ 147 * m i ^ 2 := by
    have one_le : (1 : ℚ) ≤ m i ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (pos i))
    constructor <;> nlinarith
  have digits := ((PBd.const 2).mul ((PBd.const (2 ^ 11)).mul hm.bd)).add (.const 3)
  have copies : Poly Γ fun i => parN (r i) (c * m i ^ 2) := (Poly.parN hr (by poly)).resize (digits.of_le fun i =>
    leafCount_nat_le_of_le (parN_le_two_pow (le i).1 (range i).1 (pos i) (le i).2 (range i).2))
  have factor : PBd Γ fun i => (8 * m i) ^ 80 := by poly
  refine (Gauge.of_poly copies same (blind.comp fun (r, m) => parN r (c * m ^ 2))).absorb factor (fun i => ?_)
    fun i => ?_
  · have one_le : 1 ≤ (8 * m i) ^ 80 := Nat.one_le_pow _ _ (by have := pos i; omega)
    exact le_mul_of_one_le_left (by positivity) (mod_cast one_le)
  · have count := parN_le_of_le (le i).1 (range i).1 (pos i) (le i).2 (range i).2
    refine (parN_add_one_le_TT le_rfl (le i).1 count).trans_eq ?_
    rw [TT, mul_comm, Nat.cast_pow]

/-- The case of the decoder and of the algorithms that use it. -/
theorem gauge_front_decoder (hm : PolyU Γ m) (pos : ∀ i, 1 ≤ m i) (same : Γ.ι → Γ.ι → Prop := ⊥)
    (blind : Indifferent same m := by nofun) :
    Gauge Γ (fun i => parN (m i + 1) (145 * m i ^ 2) + 1) (fun i => front (m i)) same :=
  gauge_front 145 hm hm.un_succ pos (fun i => ⟨(m i).succ_pos, le_rfl⟩) (same := same)
    (blind := blind.comp fun m => (m + 1, m))

theorem gauge_copies {R : Γ.ι → ℚ} (hr : PolyU Γ r) (hR : Poly Γ R) (pos : ∀ i, 1 ≤ r i) (same : Γ.ι → Γ.ι → Prop := ⊥)
    (blind : Indifferent same fun i => (r i, R i) := by nofun) :
    Gauge Γ (fun i => parN (r i) (R i) + 1) (fun i => parN (r i) (R i)) same := by
  refine (Gauge.of_poly (.parN hr hR) same (blind.comp fun x => parN x.1 x.2)).absorb (.const 2) (fun i => ?_)
    fun i => ?_
  · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · have copies_pos : 0 < parN (r i) (R i) := parN_pos (pos i)
    norm_cast
    omega

theorem gauge_copies_decoder (hm : PolyU Γ m) (same : Γ.ι → Γ.ι → Prop := ⊥) (blind : Indifferent same m := by nofun) :
    Gauge Γ (fun i => parN (m i + 1) (145 * m i ^ 2) + 1) (fun i => parN (m i + 1) (145 * m i ^ 2)) same :=
  gauge_copies hm.un_succ (by poly) (fun i => (m i).succ_pos) same (blind.comp fun m => (m + 1, (145 * m ^ 2 : ℚ)))

theorem gauge_copySum_decoder (hm : PolyU Γ m) (same : Γ.ι → Γ.ι → Prop := ⊥) (blind : Indifferent same m := by nofun) :
    Gauge Γ (fun i => parN (m i + 1) (145 * m i ^ 2) + 1) (fun i => copySum (m i)) same :=
  (gauge_copies_decoder hm same blind).mono (fun _ => le_rfl) fun _ => le_add_of_nonneg_right (by positivity)

theorem gauge_copies_units (hm : PolyU Γ m) (pos : ∀ i, 1 ≤ m i) (same : Γ.ι → Γ.ι → Prop := ⊥)
    (blind : Indifferent same m := by nofun) :
    Gauge Γ (fun i => parN (m i) (144 * m i ^ 2) + 1) (fun i => parN (m i) (144 * m i ^ 2)) same :=
  gauge_copies hm (by poly) pos same (blind.comp fun m => (m, (144 * m ^ 2 : ℚ)))

end

/-- `N` is at least `(N(m + 1, 145 m²) + N(m, 144 m²)) β^C` for all lengths `β` of inputs that contain a Gram matrix. -/
@[expose] def Allows (C : ℕ) (N : ℕ → ℕ → ℝ) : Prop := ∀ m β, 1 ≤ m → 8 * m ≤ β → copySum m * β ^ C ≤ N m β

section
variable {C C' : ℕ} {N : ℕ → ℕ → ℝ}

theorem allows_copySum (h : C ≤ C') : Allows C fun m β => copySum m * β ^ C' := fun m β _ _ =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (mod_cast (by omega : 1 ≤ β)) h) (by positivity)

theorem Allows.mono (h : Allows C' N) (le : C ≤ C') : Allows C N :=
  fun m β hm hβ => (allows_copySum le m β hm hβ).trans (h m β hm hβ)

/-- Section 7.3, third sentence: by Lemma 5.1 (c) this bound is at most `T(m, β)` if `C_T` is large enough. -/
theorem allows_TT (h : C + 81 ≤ C') : Allows C (TT C') := fun m β hm hβ => by
  have one_le : (1 : ℚ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hm)
  have decoder := parN_add_one_le_TT hβ m.succ_pos (par_count m.succ_pos (by linarith) hm le_rfl le_rfl)
  have units := parN_add_one_le_TT (R := 144 * m ^ 2) hβ hm (par_count hm (by linarith) hm m.le_succ (by linarith))
  have two_le : (2 : ℝ) ≤ β := by exact_mod_cast (by omega : 2 ≤ β)
  calc copySum m * β ^ C ≤ β * TT 80 m β * β ^ C := by
        gcongr
        nlinarith
    _ = front m * β ^ (C + 81) := by rw [TT]; ring
    _ ≤ TT C' m β := by
        rw [TT]
        gcongr
        linarith

theorem Allows.le (h : Allows C N) {m κ : ℕ} (hm : 1 ≤ m) (hκ : 1 ≤ κ) (G : MatrixInMemory κ m m) {input : List Word}
    (reads : toWords G <+: input := by simp [List.append_assoc]) : copySum m * bits input ^ C ≤ N m (bits input) := by
  refine h m _ hm (le_trans ?_ (Nat.mul_le_mul_left _ reads.length_le))
  rw [length_toWords_mat]
  nlinarith [Nat.mul_le_mul hκ (Nat.mul_le_mul_left m hm)]

theorem Allows.given (h : Allows C N) {m : ℕ} (hm : 1 ≤ m) (G : Matrix (Fin m) (Fin m) ℤ) {α : Type} [Enc α] {x : α}
    (part : leafCount G ≤ leafCount x := by first | exact Nat.le_add_right .. | exact le_rfl) :
    ∀ b ≥ 64, bitSize x < b → copySum m * b ^ C ≤ N m b := fun b long fits => by
  have entries : m * m ≤ leafCount G := by exact mul_le_leafCount (f := G.row) fun j => dim_le_leafCount _
  have := leafCount_le_length_bitsOf x
  refine h m b hm ((le_total m 8).elim (fun _ => by omega) fun le => (Nat.mul_le_mul_right m le).trans ?_)
  exact entries.trans (part.trans (this.trans fits.le))

end

/-! ## Las Vegas programs that read a Gram matrix -/

/-- ONE Las Vegas program for an algorithm that computes a matrix with `good` from a Gram matrix. -/
theorem exists_writesGram {ok : ∀ {m}, Matrix (Fin m) (Fin m) ℤ → Prop}
    {t : ∀ {m}, Matrix (Fin m) (Fin m) ℤ → Alg runSig (Matrix (Fin m) (Fin m) ℤ)} {N : ℕ → ℝ}
    {good : ∀ {m}, Matrix (Fin m) (Fin m) ℤ → Matrix (Fin m) (Fin m) ℤ → Prop}
    (size : ∀ {Γ : Ctx} {m : Γ.ι → ℕ} {same}, PolyU Γ m → (∀ i, 1 ≤ m i) → Indifferent same m →
      Gauge Γ (fun i => N (m i)) (fun i => copySum (m i)) same)
    (timed : ∀ {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}, PolyU Γ m → Poly Γ G →
      (∀ i, 1 ≤ m i) → (∀ i, ok (G i)) → Timed Γ runLaws (fun i => t (G i)) (fun i => N (m i)) fun i => N (m i))
    (sure : ∀ {m} {G : Matrix (Fin m) (Fin m) ℤ}, 1 ≤ m → ok G → (t G).Sure runLaws.ans (good G)) :
    ∃ᵈ (P : Resumed) (C : ℕ) (e : ℕ), ∃ τ : Tiers,
      ∀ N', Allows C N' → ∀ m κ, 1 ≤ m → 1 ≤ κ → ∀ G : MatrixInMemory κ m m,
      ok G.mat → let β := bits (toWords G)
      P.Writes [m, κ] (toWords G) (β ^ e) (t G.mat) (τ.1 [m, κ]) ∧
        (LasVegasOn P.prog [m, κ] (toWords G) (N' m β) (N' m β) fun X : MatrixInMemory (β ^ e) m m =>
          good G.mat X.mat) ∧ CircuitQubits P.prog [m, κ] (toWords G) (N' m β) := by
  obtain ⟨o, hm, hκ, input⟩ := opens_pair (fun x : Gram ok => toWords x.G) (·.hm) (·.hκ)
  replace size := size hm (·.hm) (indifferent_head (more := fun x => [x.κ]))
  replace timed := timed hm (input.ints hκ hm hm) (·.hm) (·.ok)
  obtain ⟨P, C, e, _, levels, H⟩ := o.lasVegas (fun _ _ => id) size size (fun _ => le_rfl) hm.bd hm.bd timed
  obtain ⟨τ, rfl⟩ := levels.exists_tiers
  refine ⟨P, C, e, τ, fun N' allows m κ hm hκ G hG => ?_⟩
  obtain ⟨writes, bounds⟩ := H ⟨m, κ, G, hm, hκ, hG⟩
  obtain ⟨circuits, vegas⟩ := bounds C le_rfl
  have le : _ ≤ N' m (bits (toWords G)) := allows.le hm hκ G
  exact ⟨writes, (vegas _ fun _ out => sure hm hG _ out).mono le le fun _ => id, circuits.mono le⟩

/-! ## The decoder -/

/-- The inputs in Theorems 1.4 (b) and 26.1 (a). -/
structure Aim : Type extends Inp where
  t : Fin m → ℚ

/-- The data as they are written. -/
abbrev Aim.words (p : Aim) := (p.G, p.X, p.ε, p.t)

theorem Aim.read : PolyU (.given words) (·.m) ∧ Poly (.given words) (fun p => (p.G, p.X, p.t)) ∧
    Poly (.given words) (·.ε) :=
  have input := Poly.given (x := words)
  ⟨input.fst.enum_of_matrix.un, input.fst.mk (input.snd.fst.mk input.snd.snd.snd), input.snd.snd.fst⟩

/-- The bound `β` of the decoder. -/
private abbrev Aim.bound (p : Aim) : ℕ := leafCount (p.G, p.X, p.t) + leafCount p.ε + p.m

private abbrev Aim.par (p : Aim) : Par fun (_ : ℚ) _ => True :=
  ⟨p.m, p.bound, p.ε, p.hm, Nat.le_add_left .., by unfold bound; omega, trivial⟩

private abbrev Aim.data (p : Aim) : DecoderData p.m p.bound :=
  ⟨p.G, p.X, p.t, le_add_right (Nat.le_add_right ..), p.ok.form, p.ok.short⟩

section
variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ}

private theorem isNear_iff {v : Fin m → ℤ} : IsNear G t v ↔ IsError G t (t - ratV v) := by
  have coset : ∃ y : Fin m → ℤ, t - ratV v = t + ratV y := ⟨-v, by ext; simp [sub_eq_add_neg, ratV]⟩
  rw [IsNear, IsError, and_iff_right coset, ← neg_sub t, quad_neg]

private theorem pointOf_some (v : Fin m → ℤ) : pointOf t (some (t - ratV v)) = some v := by
  simp [pointOf]

end

/-- Theorem 1.4 (b). -/
theorem thm_decoder : ∃ᵈ (P : Source) (C : ℕ), ∀ N, Allows C N → ThmDecoder P.prog N := by
  obtain ⟨hm, data, hε⟩ := Aim.read
  obtain ⟨rank, bound, error⟩ := poly_ranked (ok := fun (_ : ℚ) _ => True)
  let X (i : Par fun (_ : ℚ) _ => True) := DecoderData i.r i.β
  have held : Poly (holding X).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) := Poly.var.of_enc fun _ => rfl
  have circuit := decoder_spec.size (fine_holding (X := X) fun _ x => x.bits) rank bound error held.fst held.snd.fst
    held.snd.snd fun j => j.2.1.input j.1.one_le j.1.le
  have target := held.snd.snd
  have points : CTrial (holding X) _ _ fun j =>
      (decoderTrial j.1.β j.1.p j.2.1.G j.2.1.W j.2.1.t).compute (pointOf j.2.1.t) :=
    circuit.compute (by poly [pointOf])
  have valid (p : Aim) := p.data.input p.hm p.par.le
  obtain ⟨P, C, plans, H⟩ := exists_circuitGiven (X := X) (Y := fun i => Option (Fin i.r → ℤ))
    (N := fun i => parN (i.r + 1) (145 * i.r ^ 2))
    (R := fun i x => (decoderTrial i.β i.p x.G x.W x.t).compute (pointOf x.t)) points
    (PolyDec.pi (.fin rank.weaken) .int).option .now (par := Aim.par) hm
    ((data.un_leafCount.un_add hε.un_leafCount).un_add hm) hε (x := Aim.data) (data.of_enc fun _ => rfl)
    (gauge_copySum_decoder hm _ fun _ _ => congrArg Par.r)
    (μ := fun p => (decoder p.bound p.ε p.G p.X p.t).map (pointOf p.t))
    (by exact fun p => ((decoder_spec.law (valid p) _).map _).shown _)
  refine ⟨P, C, fun N allows => ⟨plans, fun m hm G X ε t ok => ?_⟩⟩
  let p : Aim := ⟨⟨m, G, X, ε, hm, ok⟩, t⟩
  refine (H p C le_rfl).mono (Set.singleton_subset_iff.2 ⟨p.data, rfl, rfl⟩) (allows.given hm G) (allows.given hm G) ?_
  rintro _ rfl
  refine ⟨succeeds_map.2 (PMF.pr_eq_one fun _ mem => ?_).ge, fun v near => ⟨fun v' near' => ?_, succeeds_map.2
    ((decoder_spec.finds (valid p) ok.pos (isNear_iff.1 near)).trans ((PMF.pr_singleton ..).ge.trans ?_))⟩⟩
  · obtain ⟨_ | z, found, rfl⟩ := (PMF.mem_support_map_iff ..).1 mem
    · nofun
    have hz := decoder_spec.sure found
    obtain ⟨v, rfl⟩ : ∃ v, z = t - ratV v := hz.1.elim fun y e => ⟨-y, by ext; simp [e, p, ratV]⟩
    exact fun _ e => Option.some.inj ((pointOf_some v).symm.trans e) ▸ isNear_iff.2 hz
  · exact ratV_injective (sub_right_injective (decoder_spec.unique ok.form (isNear_iff.1 near') (isNear_iff.1 near)))
  · rw [PMF.pr_map]
    exact PMF.pr_mono _ fun _ e => (congrArg (pointOf t) e).trans (pointOf_some v)

/-! ## Lists of summands -/

/-- The parameters `r`, `β`, `R`, `ε` of the circuit of Corollary 5.3. -/
abbrev AmplifyPar : Type := Par fun (p : ℚ × ℚ) β => 2 ≤ p.1 ∧ leafCount p.1 ≤ β

theorem ctrial_amplify : CTrial (holding fun i : AmplifyPar => UnitsData i.r i.β i.p.1) (fun i => parN i.r i.p.1)
    (fun i => parN i.r i.p.1) fun j => amplifyTrial j.1.β j.1.p.1 j.1.p.2 j.2.1.G j.2.1.W :=
  have held : Poly (holding fun i : AmplifyPar => UnitsData i.r i.β i.p.1).all fun j => (j.2.1.G, j.2.1.W) :=
    Poly.var.of_enc fun _ => rfl
  amplify_spec.size (fine_holding fun _ x => x.bits) poly_ranked.1 poly_ranked.2.1 poly_ranked.2.2.fst
    poly_ranked.2.2.snd held.fst held.snd fun j => j.2.1.input j.1.one_le j.1.le j.1.ok.1 j.1.ok.2

/-- The parameters of a query. -/
abbrev _root_.QL.Sieve.UnitsQuery.Valid.par {q : UnitsQuery} (h : q.Valid) : AmplifyPar :=
  ⟨q.r, leafCount q, (q.R, q.ε), h.pos, h.unitsInput.le, by size, h.two_le, h.unitsInput.leafCount_R⟩

/-- The input of a query. -/
abbrev _root_.QL.Sieve.UnitsQuery.Valid.data {q : UnitsQuery} (h : q.Valid) : UnitsData q.r (leafCount q) q.R :=
  ⟨q.G, q.W, h.unitsInput.leafCount_input, h.form, h.short⟩

theorem poly_summandsQuery {Γ : Ctx} {m : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {ε : Γ.ι → ℚ}
    (hm : PolyU Γ m) (hG : Poly Γ G) (hX : Poly Γ X) (hε : Poly Γ ε) :
    Poly Γ fun i => summandsQuery (G i) (X i) (ε i) :=
  have bound : Poly Γ fun i => (144 * m i ^ 2 : ℚ) := by poly
  UnitsQuery.poly_of hm hG hX bound hε

/-- Theorem 1.4 (d), on the machine. -/
theorem thm_summands : ∃ᵈ (P : Source) (C : ℕ), ∀ N, Allows C N → ThmSummands P.prog N := by
  have input := Poly.given (x := fun p : Inp => (p.G, p.X, p.ε))
  have hm := input.fst.enum_of_matrix.un
  have valid (p : Inp) := (summands_spec p.hm p.ok.form p.ok.short p.ok.pos (p.ok.le.trans_lt one_half_lt_one)).valid
  have formed := poly_summandsQuery hm input.fst input.snd.fst input.snd.snd
  have query := formed.held
  have size : Gauge ((Ctx.given fun p : Inp => (p.G, p.X, p.ε)).holding fun p => enc (summandsQuery p.G p.X p.ε))
      (fun p => parN p.m (144 * p.m ^ 2) + 1) (fun p => copySum p.m) (Eq on fun p => (valid p).par) :=
    (gauge_copies_units (hm.le .holding) (·.hm) _ fun _ _ => congrArg Par.r).mono (fun _ => le_rfl)
      fun _ => le_add_of_nonneg_left (by positivity)
  obtain ⟨P, C, plans, H⟩ := exists_circuitGiven (X := fun i : AmplifyPar => UnitsData i.r i.β i.p.1)
    (N := fun i => parN i.r i.p.1) (R := fun i x => amplifyTrial i.β i.p.1 i.p.2 x.G x.W) ctrial_amplify
    (PolyDec.intSub poly_ranked.1.weaken).list (.holding formed) (par := fun p => (valid p).par)
    (UnitsQuery.polyU_r query) query.un_leafCount ((UnitsQuery.poly_R query).mk (UnitsQuery.poly_ε query))
    (x := fun p => (valid p).data)
    (((UnitsQuery.poly_G query).mk (UnitsQuery.poly_W query)).of_enc fun _ => rfl) size
    (μ := fun p => (summandsQuery p.G p.X p.ε).law) fun p => amplify_spec.law (valid p).unitsInput
  refine ⟨P, C, fun N allows => ⟨plans, fun m hm G X ε ok => ?_⟩⟩
  let p : Inp := ⟨m, G, X, ε, hm, ok⟩
  refine (H p C le_rfl).mono (Set.singleton_subset_iff.2 ⟨(valid p).data, rfl, rfl⟩) (allows.given hm G)
    (allows.given hm G) ?_
  rintro _ rfl
  refine oneSided_map (fun l hl => ?_) ((valid p).le_pr.trans (PMF.pr_mono _ fun _ => isFullList_iff.2))
  obtain ⟨orthogonal, summand⟩ := unitsOk_iff.1 ((valid p).unitsOk l hl)
  exact ⟨fun Q hQ => (summand Q hQ).2, orthogonal⟩

end IntLat

end QL
