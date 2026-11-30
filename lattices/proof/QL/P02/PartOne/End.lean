/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.PartOne
import QL.P02.PartOne.Time
import QL.Algo.Lattice.Basis.Solve
public import QL.Close.Words.Shapes
public import QL.Close.Words.Untold
public import QL.P02.PartOne.TheoremA
import QL.Algo.Lattice.Qary
import QL.Lattice.Lwe.SIS
import QL.Prob.Test.Solvers
import QL.Algebra.Negacyclic.Basic
public import QL.LinAlg.Integer.Pigeonhole

/-! # Paper 2: Theorem A on the trusted machine; oracles that meet the hypotheses of the theorems of Part 1 -/

public section

namespace QL.P02

open Real Common End Euclid

section
variable {α I : Type} {O : I → Type} [Enc α] [Enc I] [∀ x, Enc (O x)] {P : PolyOracleProgram} {u n : ℕ} {a : α}
  {bd : I → ℕ} (untold : P.Untold)
include untold

theorem findsMinima_of_carries {inst : RatMatrix n n → Prop}
    {t : RatMatrix n n → Alg (Ask I O) (Option (Fin n → QVec n))}
    (carries : ∀ B, Common.HasIndependentColumns B → inst B → Carries P u (a, B) bd (t B)) (𝒪 γ e Φ) (he : 0 ≤ e)
    (fails : ∀ B, Common.HasIndependentColumns B → inst B → (t B).prob (askLaws bd 𝒪.spec)
      (fun o => ¬∃ v ∈ o, (MinimaFiltration n γ).IsSolution B v ∧ Φ B v) ≤ .ofReal e) :
    FindsMinima P u a 𝒪 n γ e Φ inst :=
  ⟨untold, fun B basis mem => (carries B basis mem).law fun _ hμ =>
    hμ.le_pr (sub_le_self 1 he) (by simpa using fails B basis mem)⟩

theorem findsClosest_of_carries {t : RatMatrix n n × QVec n → Alg (Ask I O) (Option (QVec n))}
    (carries : ∀ x, Common.HasIndependentColumns x.1 → Carries P u (a, x) bd (t x)) (𝒪 γ e) (he : 0 ≤ e)
    (fails : ∀ x, Common.HasIndependentColumns x.1 → (t x).prob (askLaws bd 𝒪.spec)
      (fun o => ¬∃ v ∈ o, (CVP n γ).IsSolution x v) ≤ .ofReal e) : FindsClosest P u a 𝒪 n γ e :=
  ⟨untold, fun x basis => (carries x basis).law fun _ hμ => hμ.le_pr (sub_le_self 1 he) (by simpa using fails x basis)⟩

end

section
variable {κ : Type} {β I : κ → Type} {O : ∀ k, I k → Type} [∀ k, Enc (β k)] [∀ k, Enc (I k)] [∀ k x, Enc (O k x)]
  [∀ k x, Dec (O k x)] {n u : κ → ℕ} {a : ∀ k, β k} {bd : ∀ k, I k → ℕ}

/-- The bases with the property `inst`. -/
@[expose] def basesWith {n : ℕ} (inst : RatMatrix n n → Prop) : Search (RatMatrix n n) fun _ => Fin n → QVec n :=
  ⟨fun B => Common.HasIndependentColumns B ∧ inst B, fun _ _ => True⟩

/-- One program for a family of algorithms for `MinimaFiltration`; it computes `u` from `a`. -/
theorem exists_findsMinima {inst : ∀ k, RatMatrix (n k) (n k) → Prop}
    {t : ∀ k, RatMatrix (n k) (n k) → Alg (Ask (I k) (O k)) (Option (Fin (n k) → QVec (n k)))}
    (fast : PolyU (posed u a fun k => basesWith (inst k)) (fun i => u i.1) ∧
      Poly (posed u a fun k => basesWith (inst k)) (fun i => a i.1) ∧
      Poly (posed u a fun k => basesWith (inst k)) (fun i => i.2.1) →
      Fast (posed u a fun k => basesWith (inst k)) (fun i => bd i.1) fun i => t i.1 i.2.1)
    (found : Poly (untoldCtx u a) a → Poly (untoldCtx u a) u := by exact fun _ => by poly) :
    ∃ᵈ s : MadeAfter,
      (∀ k B, Common.HasIndependentColumns B → inst k B → Carries s.oalg (u k) (a k, B) (bd k) (t k B)) ∧
      ∀ k 𝒪 γ e Φ, 0 ≤ e → (∀ B, Common.HasIndependentColumns B → inst k B → (t k B).prob (askLaws (bd k) 𝒪.spec)
        (fun o => ¬∃ v ∈ o, (MinimaFiltration (n k) γ).IsSolution B v ∧ Φ B v) ≤ .ofReal e) →
        FindsMinima s.oalg (u k) (a k) 𝒪 (n k) γ e Φ (inst k) := by
  obtain ⟨g, finds⟩ := exists_ticker_pair (β := fun k => RatMatrix (n k) (n k)) found
  obtain ⟨s, carries⟩ := (fast poly_posed).exists_oalg
  have after k B basis mem := (carries ⟨k, B, basis, mem⟩).after (finds k B)
  exact ⟨(g, s), after, fun k => findsMinima_of_carries (MadeAfter.untold (g, s)) (after k)⟩

/-- One program for a family of algorithms for `CVP`. -/
theorem exists_findsClosest {t : ∀ k, RatMatrix (n k) (n k) × QVec (n k) → Alg (Ask (I k) (O k)) (Option (QVec (n k)))}
    (fast : PolyU (posed u a fun k => CVP (n k) 1) (fun i => u i.1) ∧
      Poly (posed u a fun k => CVP (n k) 1) (fun i => a i.1) ∧ Poly (posed u a fun k => CVP (n k) 1) (fun i => i.2.1) →
      Fast (posed u a fun k => CVP (n k) 1) (fun i => bd i.1) fun i => t i.1 i.2.1)
    (found : Poly (untoldCtx u a) a → Poly (untoldCtx u a) u := by exact fun _ => by poly) :
    ∃ᵈ s : MadeAfter, (∀ k x, Common.HasIndependentColumns x.1 → Carries s.oalg (u k) (a k, x) (bd k) (t k x)) ∧
      ∀ k 𝒪 γ e, 0 ≤ e → (∀ x, Common.HasIndependentColumns x.1 → (t k x).prob (askLaws (bd k) 𝒪.spec)
        (fun o => ¬∃ v ∈ o, (CVP (n k) γ).IsSolution x v) ≤ .ofReal e) →
          FindsClosest s.oalg (u k) (a k) 𝒪 (n k) γ e := by
  obtain ⟨g, finds⟩ := exists_ticker_pair (β := fun k => RatMatrix (n k) (n k) × QVec (n k)) found
  obtain ⟨s, carries⟩ := (fast poly_posed).exists_oalg
  have after k x basis := (carries ⟨k, x, basis⟩).after (finds k x)
  exact ⟨(g, s), after, fun k => findsClosest_of_carries (MadeAfter.untold (g, s)) (after k)⟩

end

section
variable {α I : Type} {O : I → Type} [Enc α] [Enc I] [∀ x, Enc (O x)] {P : PolyOracleProgram} {u n : ℕ} {a : α}
  {𝒪 : RandomFunction I O} {γ γ' e : ℝ}

theorem End.FindsMinima.mono (h : FindsMinima P u a 𝒪 n γ e) (le : γ ≤ γ') : FindsMinima P u a 𝒪 n γ' e :=
  ⟨h.1, fun B hB _ => (h.2 B hB trivial).imp fun _ found => le_trans found
    (PMF.pr_mono _ fun _ ⟨v, hv, sol, _⟩ => ⟨v, hv, minima_mono sol le, trivial⟩)⟩

theorem End.FindsClosest.mono (h : FindsClosest P u a 𝒪 n γ e) (le : γ ≤ γ') : FindsClosest P u a 𝒪 n γ' e :=
  ⟨h.1, fun x hx => (h.2 x hx).imp fun _ wins => le_trans wins ((sub_CVP le).wins_le hx _)⟩

end

theorem ofReal_half_pow_le {a b : ℕ} (h : b ≤ a) : ENNReal.ofReal (2⁻¹ ^ a) ≤ .ofReal (2⁻¹ ^ b) :=
  ENNReal.ofReal_le_ofReal (half_pow_le h)

/-- Numbers `n` (or `n - 1`), `m`, `q`, `β²`, `β_∞` (or another integer, or `0` if there is none) and `δ`, with a
property. -/
structure Idx (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ → Prop) : Type where
  (n m q bsq binf : ℕ)
  δ : ℚ
  [m_ne : NeZero m]
  [q_ne : NeZero q]
  holds : P n m q bsq binf δ

attribute [instance] Idx.m_ne Idx.q_ne

/-- The number `⌈β⌉` is computed from `β²`. -/
@[poly] theorem poly_ceil_sqrt {Γ : Ctx} {b : Γ.ι → ℕ} (h : Poly Γ b) : Poly Γ fun i => ⌈√(b i)⌉₊ :=
  (poly_ceilSqrt (q := fun i => b i) (by poly)).congr fun _ => by rw [ceilSqrt_eq, Rat.cast_natCast]

/-- The programs carry out `thmA₁`, `thmA₂`. -/
@[expose] def CarriesA (P₁ P₂ : PolyOracleProgram) : Prop := ∀ (n m q bsq : ℕ) [NeZero m] [NeZero q] (δ : ℚ),
  (SisNumbers n m q bsq δ → ∀ B, Common.HasIndependentColumns B →
    Carries P₁ (m + ⌈1 / δ⌉₊) ((n, m, q, bsq, δ), B) (fun _ => sisBd m bsq) (thmA₁ n m q bsq δ B)) ∧
  (SisNumbers (n + 1) m q bsq δ → ∀ x : RatMatrix n n × QVec n, Common.HasIndependentColumns x.1 →
    Carries P₂ (m + ⌈1 / δ⌉₊ + ⌈√bsq⌉₊) ((n + 1, m, q, bsq, δ), x) (fun _ => sisBd m bsq) (thmA₂ n m q bsq δ x))

theorem exists_carriesA : ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), CarriesA s₁.oalg s₂.oalg := by
  obtain ⟨s₁, carries₁, -⟩ := exists_findsMinima (κ := Idx fun n m q bsq _ δ => SisNumbers n m q bsq δ) (n := (·.n))
    (u := fun k => k.m + ⌈1 / k.δ⌉₊) (a := fun k => (k.n, k.m, k.q, k.bsq, k.δ)) (inst := fun _ _ => True)
    (t := fun k => thmA₁ k.n k.m k.q k.bsq k.δ) (bd := fun k _ => sisBd k.m k.bsq) fun ⟨hu, ha, hB⟩ =>
      fast_thmA₁ (.of_le (by poly) hu fun _ => by omega) (by poly) (by poly) (by poly) (hu.bd.of_le fun _ => by omega)
        hB.un_dim hB (fun i => i.1.holds) fun i => i.2.2.1
  have sqrt_le (x : ℕ) : x.sqrt ≤ ⌈√x⌉₊ := mod_cast nat_sqrt_le_real_sqrt.trans (Nat.le_ceil _)
  obtain ⟨s₂, carries₂, -⟩ := exists_findsClosest (κ := Idx fun n m q bsq _ δ => SisNumbers (n + 1) m q bsq δ)
    (n := (·.n)) (u := fun k => k.m + ⌈1 / k.δ⌉₊ + ⌈√k.bsq⌉₊) (a := fun k => (k.n + 1, k.m, k.q, k.bsq, k.δ))
    (t := fun k => thmA₂ k.n k.m k.q k.bsq k.δ) (bd := fun k _ => sisBd k.m k.bsq) fun ⟨hu, ha, hx⟩ =>
      fast_thmA₂ (.of_le (by poly) hu fun _ => by omega) (by poly) (by poly) (by poly) (hu.bd.of_le fun _ => by omega)
        hx.fst.un_dim hx (hu.bd.of_le fun _ => (sqrt_le _).trans (Nat.le_add_left ..)) (fun i => i.1.holds)
        fun i => i.2.2
  exact ⟨s₁, s₂, fun n m q bsq _ _ δ => ⟨fun h B hB => carries₁ ⟨n, m, q, bsq, 0, δ, h⟩ B hB trivial,
    fun h => carries₂ ⟨n, m, q, bsq, 0, δ, h⟩⟩⟩

namespace CarriesA

variable {P₁ P₂ : PolyOracleProgram} (carries : CarriesA P₁ P₂)
include carries

private theorem reduces (untold : P₁.Untold ∧ P₂.Untold) : ReducesToSis cA P₁ P₂ := by
  intro n m q bsq _ δ 𝒪 hn hm _ hb pos le_one le
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  have h : SisNumbers (k + 1) m q bsq δ := ⟨hn, hm, hb, pos, le_one, le⟩
  have minima := (carries (k + 1) m q bsq δ).1 h
  have closest := (carries k m q bsq δ).2 h
  refine ⟨fun h𝒪 => ⟨⟨untold.1, fun B hB _ => (minima B hB).law fun _ hμ => hμ.le_pr (by simp) ?_⟩,
    untold.2, fun x hx => (closest x hx).law fun _ hμ => hμ.le_pr (by simp) ?_⟩,
    fun B hB => (minima B hB).law fun _ _ => trivial, fun x hx => (closest x hx).law fun _ _ => trivial⟩
  · rw [sub_sub_cancel]
    exact (prob_thmA₁ h h𝒪 hB).trans (ofReal_half_pow_le (by omega))
  · rw [sub_sub_cancel]
    exact (prob_thmA₂ h h𝒪 hx).trans (ofReal_half_pow_le (by omega))

private theorem stateful : ReducesStateful cA P₁ P₂ := by
  intro n m q bsq _ δ hn hm _ hb pos le_one le
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  have h : SisNumbers (k + 1) m q bsq δ := ⟨hn, hm, hb, pos, le_one, le⟩
  refine ⟨fun B hB => ((carries (k + 1) m q bsq δ).1 h B hB).runsIn _ _ fun _ hμ => le_trans ?_ (le_pr_thmA₁ h hB hμ),
    fun x hx => ((carries k m q bsq δ).2 h x hx).runsIn _ _ fun _ hμ => le_trans ?_ (le_pr_thmA₂ h hx hμ)⟩
  all_goals exact sub_le_sub_left (half_pow_le (by omega)) 1

private theorem filtration : FindsFiltration cA P₁ := by
  intro n m q bsq _ δ 𝒪 hn hm hq hb pos le_one le h𝒪 B hB
  have : NeZero m := ⟨by omega⟩
  have h : SisNumbers n m q bsq δ := ⟨hn, hm, hb, pos, le_one, le⟩
  refine ((carries n m q bsq δ).1 h B hB).law fun _ hμ => hμ.le_pr (sub_le_self 1 (by positivity)) ?_
  rw [sub_sub_cancel]
  exact (prob_thmA₁_filtered h h𝒪 hB).trans (ofReal_half_pow_le (by omega))

private theorem executesMinima : ExecutesMinima cA P₁ :=
  ⟨_, _, fun n m q bsq _ δ hn hm hb pos le_one le B hB =>
    have : NeZero m := ⟨by omega⟩
    ((carries n m q bsq δ).1 ⟨hn, hm, hb, pos, le_one, le⟩ B hB).executes⟩

private theorem executesClosest : ExecutesClosest cA P₂ :=
  ⟨_, _, fun k m q bsq _ _ δ hk hb pos le_one le x hx =>
    ((carries k m q bsq δ).2 ⟨Nat.succ_le_succ hk, NeZero.one_le, hb, pos, le_one, le⟩ x hx).executes⟩

theorem theoremA (untold : P₁.Untold ∧ P₂.Untold) : End.TheoremA cA P₁ P₂ :=
  ⟨carries.reduces untold, carries.stateful, carries.filtration, carries.executesMinima, carries.executesClosest⟩

end CarriesA

/-- P02 Theorem A (a) and (b); P03 Theorem 4.5; P02 Remark 8.6, with the programs as data. The hypotheses can be met:
`exists_sisOracle`, `exists_numbers`, `exists_obeysIn`. -/
theorem exists_theoremA : ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), End.TheoremA cA s₁.oalg s₂.oalg :=
  have ⟨s₁, s₂, carries⟩ := exists_carriesA
  ⟨s₁, s₂, carries.theoremA ⟨rfl, rfl⟩⟩

end QL.P02

/-! ## Oracles that meet the hypotheses -/

namespace QL.P02

open Real Common End Matrix Euclid

theorem exists_success_eq_one {I : Type} {O : I → Type} {A : Search I O} (h : ∀ x, ∃ y, A.IsSolution x y) (ν) :
    ∃ 𝒪 : RandomFunction I O, 𝒪.success A ν = 1 :=
  have ⟨𝒪, solves⟩ := Search.Total.exists_orc (A := ⟨⊤, A.IsSolution⟩) (p := 1) fun x _ => h x
  ⟨𝒪, (𝒪.success_le_one ..).antisymm (solves.le_success ν fun _ _ => trivial)⟩

/-- Oracles for Theorems A and 11.1 and Proposition 11.6: solutions with entries in `{-1, 0, 1}`. -/
theorem exists_sisOracle {n m q : ℕ} [NeZero q] (h : q ^ n < 2 ^ m) {S : Set (Fin m → ℤ)}
    (hS : ∀ z, z ≠ 0 → (∀ j, |z j| ≤ 1) → z ∈ S) (ν) : ∃ 𝒪 : SisOrc n m q, 𝒪.success (SISIn n m q S) ν = 1 := by
  refine exists_success_eq_one (fun A => ?_) ν
  obtain ⟨z, small, ne, kernel⟩ := SISIn.exists_sol (b := 1) h A
  exact ⟨z, hS z ne small, ne, kernel⟩

theorem sqrt_sum_sq_le {ι : Type} [Fintype ι] {z : ι → ℤ} (h : ∀ i, |z i| ≤ 1) :
    √(∑ i, z i ^ 2 : ℤ) ≤ √(Fintype.card ι) := by
  have sum_le : ∑ i, z i ^ 2 ≤ Fintype.card ι :=
    (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (sq_le_one_iff_abs_le_one _).2 (h i)).trans_eq (by simp)
  exact sqrt_le_sqrt (mod_cast sum_le)

/-- Oracles for Theorem 10.2. -/
theorem exists_msisOracle {N d m q : ℕ} [NeZero N] [NeZero q] (h : q ^ (N * d) < 2 ^ (m * N)) (ν) :
    ∃ 𝒪 : MsisOrc N d m q, 𝒪.success (ModuleSIS N d m q √(m * N : ℕ)) ν = 1 := by
  refine exists_success_eq_one (fun a => ?_) ν
  let f : (Fin m × Fin N → ℤ) →+ Fin d → Fin N → ZMod q :=
    { toFun z k :=
      (∑ i, Negacyclic.ofCoefficients (fun j => (z (i, j) : ZMod q)) * Negacyclic.ofCoefficients (a i k)).coefficients
      map_zero' := by ext; simp [Negacyclic.ofCoefficients_eq_sum]
      map_add' z z' := by ext; simp [Negacyclic.ofCoefficients_eq_sum, add_smul, add_mul, Finset.sum_add_distrib] }
  obtain ⟨z, ne, small, kernel⟩ :=
    AddMonoidHom.exists_small_kernel f (b := 1) (by simpa [Nat.card_fun, ← pow_mul] using h)
  refine ⟨fun i j => z (i, j), fun e => ne (funext fun p => congrFun₂ e p.1 p.2),
    fun k => Negacyclic.coefficients_eq_zero.1 (congrFun kernel k), ?_⟩
  simpa [Fintype.sum_prod_type] using sqrt_sum_sq_le small

theorem sisOracleExists : SisOracleExists := fun _ _ _ _ _ few le =>
  exists_sisOracle few (fun _ _ small => (sqrt_sum_sq_le small).trans (sqrt_le_sqrt (by simpa using le))) _

/-- Oracles for Corollary 11.2. -/
theorem exists_collisionOracle {n m q : ℕ} [NeZero q] (h : q ^ n < 2 ^ m) (ν) :
    ∃ 𝒪 : RandomFunction (SisInst n m q) fun _ => (Fin m → Bool) × (Fin m → Bool),
      𝒪.success (Collision n m q) ν = 1 := by
  refine exists_success_eq_one (fun A => ?_) ν
  obtain ⟨x, y, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin m → Bool => A *ᵥ fun j => ((x j).toNat : ZMod q)) (by simpa using h)
  exact ⟨(x, y), ne, same⟩

/-- Oracles for Corollary 9.1 (b). -/
theorem exists_perpOracle {n m q : ℕ} [NeZero q] {γ : ℝ} (hm : 1 ≤ m) (hγ : 1 ≤ γ) (ν) :
    ∃ 𝒪 : SisOrc n m q, 𝒪.success (ShortInKernel n m q γ) ν = 1 := by
  refine exists_success_eq_one (fun A => ?_) ν
  obtain ⟨v, mem, ne, shortest⟩ := (isBasis_relBasis A.col).exists_shortest hm
  rw [show latticeOf (kernelBasis A) = kernelLattice A from lat_relBasis A.col] at mem shortest
  obtain ⟨z, -, entries⟩ := mem_qperp.1 mem
  obtain rfl : v = fun j => (z j : ℚ) := funext fun j => by exact_mod_cast (show (v j : ℝ) = z j from entries j)
  rw [toSpace_intCast] at mem shortest
  exact ⟨z, mem, fun e => ne (by simp [e, funext_iff]),
    .inl (shortest.le.trans (le_mul_of_one_le_left (lam_nonneg ..) hγ))⟩

theorem solversExist : SolversExist where
  perp _ _ _ _ _ hm hγ := exists_perpOracle hm hγ _
  modules _ _ _ _ _ few := exists_msisOracle few _
  signs _ _ _ _ _ few hS := exists_sisOracle few hS _
  collisions _ _ _ _ few := exists_collisionOracle few _

/-- For every `n` there are `m` and `q = 2^k` as in these oracles and in the theorems, with `β² = m`. -/
theorem exists_numbers (C n : ℕ) :
    ∃ m k : ℕ, 1 ≤ m ∧ (2 ^ k) ^ n < 2 ^ m ∧ C * √m * √(n * logb 2 n) ≤ (2 ^ k : ℕ) := by
  rcases n.eq_zero_or_pos with rfl | pos
  · exact ⟨1, 0, by simp⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C ^ 2 * n ^ 3 := ⟨_, rfl⟩
  refine ⟨k * n + 1, k, by omega, pow_mul 2 k n ▸ Nat.pow_lt_pow_right one_lt_two (by omega), ?_⟩
  have logb_le : logb 2 n ≤ n := logb_le_self n.cast_nonneg
  have square_le : C ^ 2 * (k * n + 1) * (n * n) ≤ (2 ^ k) ^ 2 :=
    calc C ^ 2 * (k * n + 1) * (n * n) = k * k + C ^ 2 * n ^ 2 * 1 := by rw [hk]; ring
      _ ≤ k * k + C ^ 2 * n ^ 2 * n := by gcongr; exact pos
      _ = k * (k + 1) := by rw [hk]; ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul k.lt_two_pow_self.le k.lt_two_pow_self
      _ = _ := (sq _).symm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  calc _ ≤ (C : ℝ) ^ 2 * (k * n + 1 : ℕ) * (n * n) := by gcongr
    _ ≤ _ := mod_cast square_le

end QL.P02
