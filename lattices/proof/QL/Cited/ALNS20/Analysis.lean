/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.ALNS20.Algorithm
import QL.Algo.Lattice.Data.Basis
import QL.Num.Logs.Basic
import QL.Comb.List.Split
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # [ALNS20, Theorem 2.3], [ALS21, Theorem 2.23]: the output of the DBKZ algorithm

Each tour contracts the distance of the volumes `vol(B_[1,t])` to a fixed point [MW16, Claims 2 and 3], [Neu17]. -/

public section

namespace QL.DBKZ

open Matrix Finset Slide Common Alg Real

variable {m n κ : ℕ} {h r : ℝ} {B C : Matrix (Fin m) (Fin n) ℤ}

/-! ## The contraction, on numbers -/

/-- `ξ = 1 / (1 + n² / (4 k (k - 1)))` -/
@[expose] noncomputable def xi (n κ : ℕ) : ℝ := 1 / (1 + n ^ 2 / (4 * (κ + 1) * κ))

theorem xi_nonneg : 0 ≤ xi n κ := by
  unfold xi
  positivity

theorem one_sub_xi_nonneg : 0 ≤ 1 - xi n κ :=
  sub_nonneg.2 ((div_le_one (by positivity)).2 (le_add_of_nonneg_right (by positivity)))

/-- `ξ ≥ 4 (k - 1)² / (5 n²)` -/
private theorem le_xi (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) : 4 * κ ^ 2 / (5 * n ^ 2) ≤ xi n κ := by
  have κ_pos : (0 : ℝ) < κ := mod_cast hκ
  have κ_le : (κ : ℝ) ≤ n := mod_cast (by omega : κ ≤ n)
  have n_pos : (0 : ℝ) < n := κ_pos.trans_le κ_le
  rw [xi, le_one_div (by positivity) (by positivity), one_div_div]
  calc (1 + n ^ 2 / (4 * (κ + 1) * κ) : ℝ) ≤ n ^ 2 / κ ^ 2 + n ^ 2 / (4 * κ * κ) := by
        gcongr
        exacts [(one_le_div (by positivity)).2 (by gcongr), le_add_of_nonneg_right zero_le_one]
    _ = 5 * n ^ 2 / (4 * κ ^ 2) := by field

/-- `y_t + r t (n - t)`, where `y_t = t (n - t) log h² / (k - 1)` is the fixed point [MW16, Claim 2], with the
index and on the scale of `dev`. -/
@[expose] noncomputable def envelope (h : ℝ) (n κ : ℕ) (r : ℝ) (t : ℕ) : ℝ := (2 * log h / κ + r) * (t * (n - t))

private theorem envelope_sub {t : ℕ} (ht : t ≤ n) : envelope h n κ r (n - t) = envelope h n κ r t := by
  rw [envelope, envelope, Nat.cast_sub ht]
  ring

/-- The inductive step in the proof of [MW16, Claim 3]. -/
private theorem le_envelope_succ (hκ : 1 ≤ κ) (hr : 0 ≤ r) {i : ℕ} {x₀ x₁ x₂ : ℝ}
    (near : x₀ ≤ envelope h n κ ((1 - xi n κ) * r) i) (far : x₂ ≤ envelope h n κ r (i + (κ + 1)))
    (gain : x₁ ≤ x₀ + (2 * log h + (x₂ - x₀) / (κ + 1))) : x₁ ≤ envelope h n κ ((1 - xi n κ) * r) (i + 1) := by
  have slack : xi n κ * ((i + (κ + 1)) * (n - (i + (κ + 1)))) ≤ (1 - xi n κ) * ((κ + 1) * κ) :=
    calc _ ≤ xi n κ * (n ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (n - 2 * (i + (κ + 1)) : ℝ)]) xi_nonneg
      _ = _ := by
        unfold xi
        field
  simp only [envelope, Nat.cast_add, Nat.cast_one] at near far ⊢
  generalize xi n κ = ξ at *
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < κ + 1 by positivity)
  calc (κ + 1) * x₁ ≤ (κ + 1) * (x₀ + (2 * log h + (x₂ - x₀) / (κ + 1))) := by gcongr
    _ = κ * x₀ + x₂ + (κ + 1) * (2 * log h) := by field_simp; ring
    _ ≤ κ * ((2 * log h / κ + (1 - ξ) * r) * (i * (n - i))) +
          (2 * log h / κ + r) * ((i + (κ + 1)) * (n - (i + (κ + 1)))) + (κ + 1) * (2 * log h) := by gcongr
    _ = (κ + 1) * ((2 * log h / κ + (1 - ξ) * r) * ((i + 1) * (n - (i + 1)))) +
          r * (ξ * ((i + (κ + 1)) * (n - (i + (κ + 1)))) - (1 - ξ) * ((κ + 1) * κ)) := by field_simp; ring
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.2 slack))

/-- The printed number of tours makes the distance to the fixed point small. -/
private theorem tours_suffice {N : ℕ} {b ε : ℝ} (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hb : 1 ≤ b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hN : 2 * n ^ 2 / κ ^ 2 * logb 2 (n * logb 2 (5 * b) / ε) ≤ N) : (1 - xi n κ) ^ N * log b * n ≤ log (1 + ε) := by
  have κ_pos : (0 : ℝ) < κ := mod_cast hκ
  have one_le_n : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
  have one_le_logb : 1 ≤ logb 2 (5 * b) := one_le_logb (by linarith)
  set X := n * logb 2 (5 * b) / ε with X_eq
  have one_le_X : 1 ≤ X := (one_le_div h0).2 (h1.trans (one_le_mul_of_one_le_of_one_le one_le_n one_le_logb))
  have log_le : log X ≤ N * (4 * κ ^ 2 / (5 * n ^ 2)) :=
    calc log X = log 2 * logb 2 X := by rw [logb]; field
      _ ≤ 8 / 5 * logb 2 X := by gcongr; exacts [logb_nonneg one_lt_two one_le_X, by linarith [log_two_lt_d9]]
      _ = 2 * n ^ 2 / κ ^ 2 * logb 2 X * (4 * κ ^ 2 / (5 * n ^ 2)) := by field
      _ ≤ _ := by gcongr
  have pow_le : (1 - xi n κ) ^ N ≤ X⁻¹ :=
    calc (1 - xi n κ) ^ N ≤ exp (-(N * xi n κ)) := Real.one_sub_pow_le_exp (sub_nonneg.1 one_sub_xi_nonneg) N
      _ ≤ exp (-(N * (4 * κ ^ 2 / (5 * n ^ 2)))) := by gcongr; exact le_xi hκ hn
      _ ≤ exp (-log X) := by gcongr
      _ = X⁻¹ := by rw [exp_neg, exp_log (by positivity)]
  have two_pow_le : (2 : ℝ) ^ ε ≤ 1 + ε := by
    simpa [one_add_one_eq_two] using rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0.le h1
  calc (1 - xi n κ) ^ N * log b * n ≤ X⁻¹ * log (5 * b) * n := by gcongr <;> num
    _ = log (2 ^ ε) := by
        rw [log_rpow two_pos, X_eq, logb]
        have := log_pos (show 1 < 5 * b by linarith)
        field
    _ ≤ log (1 + ε) := by gcongr

/-! ## One tour -/

/-- The number `x_i` of the printed proof is `dev C (k + i - 1) / (2 ln 2)`. -/
@[expose] noncomputable def dev (C : Matrix (Fin m) (Fin n) ℤ) (t : ℕ) : ℝ := logVol C t - t / n * logVol C n

/-- `dev C t ≤ y_t + r t (n - t)` -/
@[expose] def Near (h : ℝ) (κ : ℕ) (r : ℝ) (C : Matrix (Fin m) (Fin n) ℤ) (t : ℕ) : Prop :=
  dev C t ≤ envelope h n κ r t

private theorem dev_self (hn : n ≠ 0) : dev C n = 0 := by simp [dev, hn]

/-- The change of the numbers `x_j`, counted from the end at which a sweep begins, in round `i` of the sweep. -/
private structure Advance (h : ℝ) (n κ i : ℕ) (x x' : ℕ → ℝ) : Prop where
  outside : ∀ j ≤ n, j ≤ i ∨ i + (κ + 1) ≤ j → x' j = x j
  gain : x' (i + 1) ≤ x i + (2 * log h + (x (i + (κ + 1)) - x i) / (κ + 1))

private theorem Step.dev_outside {a s t u : ℕ} {C' : Matrix (Fin m) (Fin n) ℤ} (H : Step h κ a s t u C C')
    (ha : κ + 1 + a ≤ n) {j : ℕ} (hj : j ≤ n) (out : j ≤ a ∨ κ + 1 + a ≤ j) : dev C' j = dev C j := by
  rw [dev, H.outside j hj out, H.outside n le_rfl (.inr ha), dev]

private theorem Step.dev_gain {a s t u : ℕ} {C' : Matrix (Fin m) (Fin n) ℤ} (H : Step h κ a s t u C C')
    (ha : κ + 1 + a ≤ n)
    (neighbor : (s : ℝ) = t + (u - t) / (κ + 1)) : dev C' s ≤ dev C t + (2 * log h + (dev C u - dev C t) / (κ + 1)) :=
  calc dev C' s = logVol C' s - s / n * logVol C n := by rw [dev, H.outside n le_rfl (.inr ha)]
    _ ≤ logVol C t + (2 * log h + (logVol C u - logVol C t) / (κ + 1)) - s / n * logVol C n := by
        gcongr
        exact H.gain
    _ = dev C t + (2 * log h + (dev C u - dev C t) / (κ + 1)) := by
        rw [dev, dev, neighbor]
        ring

/-- After `i` rounds of a sweep that began with `C`, the numbers up to `i` have come nearer to the fixed point. -/
private structure Swept (h : ℝ) (κ : ℕ) (r : ℝ) (x : Matrix (Fin m) (Fin n) ℤ → ℕ → ℝ) (C : Matrix (Fin m) (Fin n) ℤ)
    (i : ℕ) (D : Matrix (Fin m) (Fin n) ℤ) : Prop where
  same : Same C D
  near : ∀ j ≤ i, x D j ≤ envelope h n κ ((1 - xi n κ) * r) j
  far : ∀ j ≤ n, i + (κ + 1) ≤ j → x D j ≤ envelope h n κ r j

section
variable (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hr : 0 ≤ r) (hC : (gram C).PosDef)

include hκ hr in
/-- A sweep over the blocks, in either direction: `x D j` is the number at the distance `j` from the first end. -/
private theorem sure_sweep {x : Matrix (Fin m) (Fin n) ℤ → ℕ → ℝ} {L : List ℕ}
    {f : ℕ → Matrix (Fin m) (Fin n) ℤ → Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ)} (start : x C 0 = 0)
    (round : ∀ u a v D, L = u ++ a :: v → Same C D → u.length + (κ + 1) ≤ n ∧
      (f a D).Sure (hsvpAns m _ h) fun D' => Same D D' ∧ Advance h n κ u.length (x D) (x D'))
    (far : ∀ j ≤ n, κ + 1 ≤ j → x C j ≤ envelope h n κ r j) :
    (forEach L C f).Sure (hsvpAns m _ h) fun C' =>
      Same C C' ∧ ∀ j ≤ L.length, x C' j ≤ envelope h n κ ((1 - xi n κ) * r) j := by
  have first : Swept h κ r x C 0 C := ⟨.refl, by simp [start, envelope], by simpa using far⟩
  refine (Sure.forEach (fun u => Swept h κ r x C u.length) first fun u a v D e swept => ?_).mono
    fun _ swept => ⟨swept.same, swept.near⟩
  obtain ⟨le, sure⟩ := round u a v D e swept.same
  rw [List.length_append, List.length_singleton]
  refine sure.mono fun D' ⟨same, advance⟩ => { same := swept.same.trans same, near := ?near, far := ?far }
  case near =>
    intro j hj
    obtain rfl | lt := hj.eq_or_lt
    · exact le_envelope_succ hκ hr (swept.near _ le_rfl) (swept.far _ le le_rfl) advance.gain
    · exact (advance.outside j (by omega) (by omega)).trans_le (swept.near j (by omega))
  case far => exact fun j hj hj' => (advance.outside j hj (by omega)).trans_le (swept.far j hj (by omega))

include hh hκ hn hr hC

/-- Lines 2 to 4. -/
private theorem sure_forward (H : ∀ t ≤ n, κ + 1 ≤ t → Near h κ r C t) :
    (forEach (List.range (n - (κ + 1))) C (svpReduce 3 κ)).Sure (hsvpAns m _ h) fun C' =>
      Same C C' ∧ ∀ t, t + (κ + 1) ≤ n → Near h κ ((1 - xi n κ) * r) C' t := by
  refine (sure_sweep hκ hr (x := dev) (by simp [dev]) (fun u a v D e same => ?_) H).mono
    fun C' ⟨same, near⟩ => ⟨same, fun t ht => near t (by rw [List.length_range]; omega)⟩
  obtain ⟨rfl, lt⟩ := List.range_eq_append_cons e
  have ha : κ + 1 + u.length ≤ n := by omega
  refine ⟨by omega, (calls_svpReduce hh (same.posDef hC) ha).sure.mono fun _ S => ⟨S.same, ?outside, ?gain⟩⟩
  case outside => exact fun j hj out => S.dev_outside ha hj (by omega)
  case gain => exact S.dev_gain ha (by push_cast; field_simp; ring)

/-- Lines 5 to 7. -/
private theorem sure_backward (H : ∀ t, t + (κ + 1) ≤ n → Near h κ r C t) :
    (forEach (List.range (n - κ)).reverse C (dsvpReduce 6 κ)).Sure (hsvpAns m _ h) fun C' =>
      Same C C' ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) * r) C' t := by
  refine (sure_sweep hκ hr (C := C) (x := fun D j => dev D (n - j)) (dev_self (by omega)) ?round ?far).mono
    fun C' ⟨same, near⟩ => ⟨same, ?near⟩
  case round =>
    intro u a v D e same
    have position : a + u.length + 1 = n - κ := List.reverse_range_eq_append_cons e
    have ha : κ + 1 + a ≤ n := by omega
    refine ⟨by omega, (calls_dsvpReduce hh (same.posDef hC) ha).sure.mono fun _ S => ⟨S.same, ?outside, ?gain⟩⟩
    case outside => exact fun j hj out => S.dev_outside ha (by omega) (by omega)
    case gain =>
      rw [show n - (u.length + 1) = a + κ by omega, show n - u.length = a + (κ + 1) by omega,
        show n - (u.length + (κ + 1)) = a by omega]
      exact S.dev_gain ha (by push_cast; field_simp; ring)
  case far => exact fun j hj hj' => (H (n - j) (by omega)).trans_eq (envelope_sub hj)
  case near =>
    intro t ht ht'
    have reflected : dev C' (n - (n - t)) ≤ envelope h n κ ((1 - xi n κ) * r) (n - t) :=
      near (n - t) (by rw [List.length_reverse, List.length_range]; omega)
    rwa [Nat.sub_sub_self ht, envelope_sub ht] at reflected

/-- [MW16, Claim 3], [Neu17], in a one-sided form. -/
theorem sure_tour (H : ∀ t ≤ n, κ + 1 ≤ t → Near h κ r C t) : (tour κ C).Sure (hsvpAns m _ h) fun C' =>
    Same C C' ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) * r) C' t := by
  have nonneg : 0 ≤ (1 - xi n κ) * r := mul_nonneg one_sub_xi_nonneg hr
  have twice_le : (1 - xi n κ) * ((1 - xi n κ) * r) ≤ (1 - xi n κ) * r :=
    mul_le_of_le_one_left nonneg (sub_le_self _ xi_nonneg)
  refine (sure_forward hh hκ hn hr hC H).bind fun D ⟨same, near⟩ => ?_
  refine (sure_backward hh hκ hn nonneg (same.posDef hC) near).mono fun D' ⟨same', near'⟩ => ?_
  refine ⟨same.trans same', fun t ht ht' => (near' t ht ht').trans ?_⟩
  unfold envelope
  gcongr
  num

/-- Lines 1 to 8. -/
private theorem sure_tours (N : ℕ) (H : ∀ t ≤ n, κ + 1 ≤ t → Near h κ r C t) :
    (forEach (List.range N) C (tourAt κ N)).Sure (hsvpAns m _ h) fun C' =>
      Same C C' ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) ^ N * r) C' t := by
  refine (Sure.forEach (fun u D => Same C D ∧ ∀ t ≤ n, κ + 1 ≤ t → Near h κ ((1 - xi n κ) ^ u.length * r) D t)
    ⟨.refl, by simpa using H⟩ fun u _ _ D _ ⟨same, near⟩ => ?_).mono fun D => by rw [List.length_range]; exact id
  have nonneg : 0 ≤ (1 - xi n κ) ^ u.length * r := mul_nonneg (pow_nonneg one_sub_xi_nonneg _) hr
  refine .step_bind ((sure_tour hh hκ hn nonneg (same.posDef hC) near).mono fun D' ⟨same', near'⟩ =>
    ⟨same.trans same', ?_⟩)
  rwa [List.length_append, List.length_singleton, pow_succ', mul_assoc]

end

/-! ## The output -/

/-- The starting point: the distance parameter is `log ‖B₀‖²`. -/
private theorem near_start (hh : 1 ≤ h) (hn : κ + 1 ≤ n) (hC : (gram C).PosDef) {b : ℝ} (hb : 1 ≤ b)
    (le : ∀ t < n, (gs (gram C) t : ℝ) ≤ b ^ 2) (t : ℕ) (ht : t ≤ n) : Near h κ (2 * log b) C t := by
  obtain rfl | lt := ht.eq_or_lt
  · simp [Near, envelope, dev_self (show t ≠ 0 by omega)]
  have vol_le : (vol (gram C) t : ℝ) ≤ (b ^ 2) ^ t :=
    calc (vol (gram C) t : ℝ) = ∏ i ∈ range t, (gs (gram C) i : ℝ) := Rat.cast_prod ..
      _ ≤ ∏ _ ∈ range t, b ^ 2 :=
          prod_le_prod₀ (fun i _ => mod_cast (gs_pos hC i).le) fun i hi => le i ((mem_range.1 hi).trans lt)
      _ = (b ^ 2) ^ t := by simp
  have total_nonneg : 0 ≤ logVol C n := log_nonneg (mod_cast one_le_vol_gram hC le_rfl)
  calc dev C t ≤ logVol C t := sub_le_self _ (by positivity)
    _ ≤ log ((b ^ 2) ^ t) := log_le_log (mod_cast vol_pos hC t) vol_le
    _ = (0 + 2 * log b) * (t * 1) := by
      rw [log_pow, log_pow]
      push_cast
      ring
    _ ≤ envelope h n κ (2 * log b) t := by
        have gap : (1 : ℝ) ≤ n - t := by rw [le_sub_iff_add_le']; exact_mod_cast lt
        have := log_nonneg hb
        have := log_nonneg hh
        unfold envelope
        gcongr
        positivity

/-- Line 9. -/
private theorem Step.logVol_one_le {C' : Matrix (Fin m) (Fin n) ℤ} (S : Step h κ 0 (0 + 1) 0 (0 + (κ + 1)) C C')
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hr : 0 ≤ r) (near : Near h κ r C (κ + 1)) :
    logVol C' 1 ≤ (n - 1) / κ * (2 * log h) + r * n + logVol C n / n := by
  have n_pos : 0 < n := by omega
  have block_le : logVol C (κ + 1) ≤ (2 * log h / κ + r) * ((κ + 1) * (n - (κ + 1))) + (κ + 1) / n * logVol C n := by
    simpa [Near, dev, envelope] using near
  calc logVol C' 1 ≤ 2 * log h + logVol C (κ + 1) / (κ + 1) := by simpa using S.gain
    _ ≤ 2 * log h + ((2 * log h / κ + r) * ((κ + 1) * (n - (κ + 1))) + (κ + 1) / n * logVol C n) / (κ + 1) := by gcongr
    _ = (n - 1) / κ * (2 * log h) + r * (n - (κ + 1)) + logVol C n / n := by field_simp; ring
    _ ≤ _ := by gcongr; num

/-- The output, on Gram matrices; `b` is a bound for `‖B₀‖`. -/
theorem sure_dbkz {N : ℕ} {b ε : ℝ} (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hB : (gram B).PosDef) (h0 : 0 < ε)
    (h1 : ε ≤ 1) (hb : 0 ≤ b) (le : ∀ j, (gram B j j : ℝ) ≤ b ^ 2)
    (hN : 2 * n ^ 2 / κ ^ 2 * logb 2 (n * logb 2 (5 * b) / ε) ≤ N) :
    (dbkz κ N B).Sure (hsvpAns m _ h) fun C => Same B C ∧ ∀ j : Fin n, j.1 = 0 →
      (gram C j j : ℝ) ≤ ((1 + ε) * h ^ ((n - 1) / κ : ℝ)) ^ 2 * ((gram B).det : ℝ) ^ (1 / n : ℝ) := by
  have gs_le (t) (ht : t < n) : (gs (gram B) t : ℝ) ≤ b ^ 2 := by
    rw [gs, dite_eq_left ht]
    exact (Rat.cast_le.2 (gsSq_le_diag hB _)).trans (le _)
  have one_le_b : 1 ≤ b := by
    have one_le_first : 1 ≤ gs (gram B) 0 := by simpa [vol] using one_le_vol_gram hB (k := 1) (by omega)
    exact (one_le_sq_iff₀ hb).1 (le_trans (mod_cast one_le_first) (gs_le 0 (by omega)))
  have start_nonneg : 0 ≤ 2 * log b := mul_nonneg zero_le_two (log_nonneg one_le_b)
  refine (sure_tours hh hκ hn start_nonneg hB N fun t ht _ => near_start hh hn hB one_le_b gs_le t ht).bind
    fun C ⟨same, near⟩ => (calls_svpReduce hh (same.posDef hB) (a := 0) hn).sure.mono fun D S => ?_
  refine ⟨same.trans S.same, fun j hj => ?_⟩
  have diag_pos : 0 < gram D j j := ((same.trans S.same).posDef hB).diag_pos
  have first_eq : logVol D 1 = log (gram D j j) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 j.pos
    obtain rfl : j = 0 := Fin.ext hj
    simp [logVol, vol, gs]
  rw [← log_le_log_iff (by positivity) (by positivity), ← first_eq]
  calc logVol D 1 ≤ (n - 1) / κ * (2 * log h) + (1 - xi n κ) ^ N * (2 * log b) * n + logVol C n / n :=
        S.logVol_one_le hκ hn (mul_nonneg (pow_nonneg one_sub_xi_nonneg N) start_nonneg) (near _ hn le_rfl)
    _ = 2 * ((1 - xi n κ) ^ N * log b * n + (n - 1) / κ * log h) + 1 / n * log (gram B).det := by
        rw [logVol, vol_self (same.posDef hB), same.det_gram]
        ring
    _ ≤ 2 * (log (1 + ε) + (n - 1) / κ * log h) + 1 / n * log (gram B).det := by
        gcongr
        exact tours_suffice hκ hn one_le_b h0 h1 hN
    _ = log (((1 + ε) * h ^ ((n - 1) / κ : ℝ)) ^ 2 * ((gram B).det : ℝ) ^ (1 / n : ℝ)) := by
        rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
          log_rpow (by positivity), log_rpow (by positivity), Nat.cast_ofNat]

theorem Same.lat_eq (H : Same B C) : latticeOf (ratM C) = latticeOf (ratM B) := by
  obtain ⟨U, hU, rfl⟩ := H
  rw [ratM, Matrix.map_mul]
  exact latP_mul _ (by rwa [det_transpose])

private theorem norm_col_sq (C : Matrix (Fin m) (Fin n) ℤ) (j) :
    ‖toSpace ((ratM C).col j)‖ ^ 2 = gram C j j := norm_pt_two_sq _

theorem norm_col_le (B : Matrix (Fin m) (Fin n) ℤ) (j) :
    ‖toSpace ((ratM B).col j)‖ ≤ √(normSq B) :=
  le_sqrt_of_sq_le ((norm_col_sq B j).trans_le (mod_cast gram_le_normSq B j))

/-- [ALS21, Theorem 2.23], the output: for `n ≥ k ≥ 2`, `h ≥ 1`, `0 < ε ≤ 1`, `b ≥ ‖B₀‖` and at
least the printed number of tours, a basis of the lattice with `‖b₁‖ ≤ (1 + ε) h^((n - 1) / (k - 1)) vol^(1/n)`. -/
theorem dbkz_spec {N : ℕ} {b ε : ℝ} (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hB : HasIndependentColumns (ratM B)) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (le : ∀ j, ‖toSpace ((ratM B).col j)‖ ≤ b)
    (hN : 2 * n ^ 2 / κ ^ 2 * logb 2 (n * logb 2 (5 * b) / ε) ≤ N) :
    (dbkz κ N B).Sure (hsvpAns m _ h) fun C => HasIndependentColumns (ratM C) ∧
      latticeOf (ratM C) =
      latticeOf (ratM B) ∧ ‖toSpace ((ratM C).col ⟨0, by omega⟩)‖ ≤
        (1 + ε) * h ^ ((n - 1) / κ : ℝ) * Euclid.normalizedDet (latticeOf (ratM B)) := by
  have b_nonneg : 0 ≤ b := (norm_nonneg _).trans (le ⟨0, by omega⟩)
  have diag_le (j) : (gram B j j : ℝ) ≤ b ^ 2 := (norm_col_sq B j).ge.trans (pow_le_pow_left₀ (norm_nonneg _) (le j) 2)
  refine (sure_dbkz hh hκ hn hB.posDef h0 h1 b_nonneg diag_le hN).mono fun C ⟨same, first_le⟩ => ?_
  refine ⟨isBasis_iff_posDef.2 (same.posDef hB.posDef), same.lat_eq, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_col_sq, mul_pow, nd_sq hB.posDef]
  exact first_le _ rfl

/-- The output with the number of tours that is computed. -/
theorem dbkz_tours_spec {ε : ℚ} (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hB : HasIndependentColumns (ratM B)) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (dbkz κ (tours κ B ε) B).Sure (hsvpAns m _ h) fun C => HasIndependentColumns (ratM C) ∧
      latticeOf (ratM C) = latticeOf (ratM B) ∧
        ‖toSpace ((ratM C).col ⟨0, by omega⟩)‖ ≤
        (1 + ε) * h ^ ((n - 1) / κ : ℝ) * Euclid.normalizedDet (latticeOf (ratM B)) :=
  dbkz_spec hh hκ hn hB (mod_cast h0) (mod_cast h1) (norm_col_le B) (enough_le_tours ..)

end QL.DBKZ
