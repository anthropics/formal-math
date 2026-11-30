/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Numbers
public import QLStatement.Base.Number.RealSubfield
public import QLStatement.Base.Number.Modules
public import QLStatement.P01.Three.Word

/-! TRUSTED. No machine here. The numbers that the algorithms of Part 3 of paper 1 compute from approximations of real
numbers (Convention 17.6, the two remarks after Definition D.2). The print leaves the approximations free. -/

public section

namespace QL

open Real Boot

variable {k δ : ℕ}

/-- The last of the points `(rk W, exp(-2N deg W))` in `P` of rank at most `g`. -/
@[expose] def lastLe (P : List (ℕ × ℚ)) (g : ℕ) : ℕ × ℚ := ((P.filter (·.1 ≤ g)).argmax Prod.fst).getD (0, 1)

/-- The first of the points in `P` of rank greater than `g`. -/
@[expose] def firstGt (P : List (ℕ × ℚ)) (g : ℕ) : ℕ × ℚ := ((P.filter (g < ·.1)).argmin Prod.fst).getD (0, 1)

namespace Approx

/-- The slope `μ(U)` of a lattice of rank `δ` over `𝓞_N`, from the number `r = exp(-2N deg U)` of Lemma C.4 (c). -/
@[expose] noncomputable def slopeOf (N δ : ℕ) (r : ℚ) : ℝ := -log r / (2 * N * δ : ℕ)

/-- The value at `g` of the polygon over `𝓞_N` whose vertices have the points `P`. -/
@[expose] noncomputable def heightAt (N : ℕ) (P : List (ℕ × ℚ)) (g : ℕ) : ℝ :=
  let p := lastLe P g
  let q := firstGt P g
  (-(((q.1 - g) / (q.1 - p.1) : ℚ) * log p.2 + ((g - p.1) / (q.1 - p.1) : ℚ) * log q.2)) / (2 * N : ℕ)

/-- The number y = B_g(m) - c_Q - 2 of Construction 17.12, part 3, with c_Q = 22 log Θ (Definition 22.2), if `P` lists
the points of the vertices of `p_𝒲`. -/
@[expose] noncomputable def yOf (N δ M : ℕ) (Θ : ℚ) (P : List (ℕ × ℚ)) (A : ℚ) (g m : ℕ) : ℝ :=
  2 * m * heightAt N P g + (1 - 1 / (2 * tau δ)) * A * tg δ g * m + A * M / 2 + cErr Const.Cc N δ M - 22 * log Θ - 2

end Approx

open Approx in
/-- Procedures that approximate the real numbers from which the algorithms compute, and a numbering of the places. -/
class Part3.Apps where
  ratLog : ∀ r : ℚ, HasApp (log r)
  ratExp : ∀ y : ℚ, HasApp (exp y)
  root : ∀ n q, HasApp (log (ratRoot n q))
  place : ∀ k, Fin (2 ^ k) ≃ Place (EN k)
  basis : ∀ {k} (v : Place (EN k)) j, HasApp (v (theta k j))
  roots : ∀ {k} (v : Place (EN k)) h, HasApp √(v h)
  rho : ∀ (N m : ℕ) (e s : ℚ), HasApp (log (Theta0 N m * √e * √s))
  scale : ∀ x : ℚ, HasApp (log (16 * x))
  a0 : ∀ N : ℕ, HasApp (log (Const.Ca * Theta0 N N ^ 4))
  mc : ∀ (N δ : ℕ) (η : ℚ), HasApp (log (mcBound Const.Cm N δ η))
  M : ∀ (N δ : ℕ) (η : ℚ), HasApp (log (exp (Const.CM * bigL N δ η)))
  theta : ∀ N δ D : ℕ, HasApp (log (Delta N δ D ^ Const.CTheta))
  start : ∀ (N δ b : ℕ) (r : ℚ), HasApp (log (max 1 (log b - 2 * slopeOf N δ r)))
  bound : ∀ {δ} (N : ℕ) (r A : ℚ) (ν : Shape δ),
    HasApp (log (dimV ν * exp (2 * ν.eval (· * slopeOf N δ r) + A * ν.f)))
  sum : ∀ N δ M Θ P A g m, HasApp (log (exp (yOf N δ M Θ P A g m)))

namespace Part3.Apps

attribute [instance_reducible, scoped instance] ratLog ratExp root basis roots Apps.rho scale a0 mc M Apps.theta start
  bound sum

end Part3.Apps

open scoped Part3.Apps

/-- Where no other rule is named, the numbers `x ≃ B` are computed as printed. -/
noncomputable instance [DegreeFacts] [Part3.Apps] : Pow2Rule := .printed

variable [DegreeFacts] [Part3.Apps] [Pow2Rule]

variable (k) in
/-- The numbers `θ_(j,v)` to `p` binary places (second remark after Definition D.2). -/
@[expose] noncomputable def Descent.basisTable (p : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ :=
  .of fun j v => app (Part3.Apps.place k v (theta k j)) p

/-- The numbers `h_v^(1/2)` to `p` binary places. -/
@[expose] noncomputable def Descent.rootRow (p : ℕ) (h : EN k) (v : Fin (2 ^ k)) : ℚ := app √(Part3.Apps.place k v h) p

/-- `x ≃ q^(1/2)`. -/
@[expose] noncomputable def nearSqrt (q : ℚ) : ℚ := simeq (ratRoot 2 q)

/-- Proof of Proposition 21.14, Step 1: `ϱ ≃ Θ₀(N, m_Z) ε s^(1/2)`, from `N`, `m_Z`, `ε²` and `s`. -/
@[expose] noncomputable def nearRho (N m : ℕ) (e s : ℚ) : ℚ := simeq (Theta0 N m * √e * √s)

/-- Proof of Proposition 19.7: `ϱ ≃ Θ₀(N) s^(1/2)`. -/
@[expose] noncomputable def rootErr (N : ℕ) (s : ℚ) : ℚ := nearRho N N 1 s

/-- Proof of Proposition 21.14, Step 1: `X ≃ 16 x` for `x = ∑ ϱ_α`. -/
@[expose] noncomputable def Square.nearX (x : ℚ) : ℚ := simeq (16 * x)

/-- Definition 17.7: a₀ ≃ C_a Θ₀(N)⁴, for a field of degree N. -/
@[expose] noncomputable def RankTwo.a0 (N : ℕ) : ℚ := simeq (Const.Ca * Theta0 N N ^ 4)

namespace Approx

/-- Section 16.2: m_c ≃ C_m δ² log(2δN/η)/η. -/
@[expose] noncomputable def mcOf (N δ : ℕ) (η : ℚ) : ℕ := simNat (mcBound Const.Cm N δ η)

/-- Section 16.2: M ≃ exp(C_M 𝖫). -/
@[expose] noncomputable def MOf (N δ : ℕ) (η : ℚ) : ℕ := simNat (exp (Const.CM * bigL N δ η))

/-- Section 16.2: D = 16 τ M. -/
@[expose] noncomputable def DOf (N δ : ℕ) (η : ℚ) : ℕ := 16 * tau δ * MOf N δ η

/-- Definition 22.2: Θ ≃ Δ^{C_Θ}. -/
@[expose] noncomputable def thetaOf (N δ D : ℕ) : ℕ := simNat (Delta N δ D ^ Const.CTheta)

/-- Construction 17.15, part 1: A₀ ≃ max{1, log b - 2 μ(U)}, from r = exp(-2N deg U). -/
@[expose] noncomputable def slackOf (N δ b : ℕ) (r : ℚ) : ℚ := simeq (max 1 (log b - 2 * slopeOf N δ r))

/-- Construction 17.15, part 1: s ≃ rk L_ν · exp(2 p_𝒲(ν) + A₀ f(ν)) for 𝒲 = {0, U}, where p_𝒲(g) = g μ(U). -/
@[expose] noncomputable def scaleOf (N : ℕ) (r A : ℚ) (ν : Shape δ) : ℚ :=
  simeq (dimV ν * exp (2 * ν.eval (· * slopeOf N δ r) + A * ν.f))

/-- Construction 17.12, part 3: e^{Ω_sum} ≃ e^y. -/
@[expose] noncomputable def sumOf (N δ M : ℕ) (Θ : ℚ) (P : List (ℕ × ℚ)) (A : ℚ) (g m : ℕ) : ℚ :=
  simeq (exp (yOf N δ M Θ P A g m))

end Approx

end QL
