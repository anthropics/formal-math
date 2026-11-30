/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Coins.Text
public import QL.P02.Tower.Params
public import QL.P02.Tower.Tools
import QL.P02.Sis.Trial

/-! # Paper 2, Lemma 11.9: the properties of the vectors `y` and `w`, (Correctness) -/

public section

namespace QL.P02.Tw

open Matrix Common Alg Draw

variable {n m q : ℕ} (T : Tw n m q)

/-! ## Algorithm 11.8: the records of a run and their distribution for a stateless oracle
The records hold the transcript and the vectors that it determines (`exists_calls`). -/

/-! ### The records

The function `ev` is `c ↦ 𝐚(c)`, read in `ℤ_q^n`. The distributions pass over all tuples, indices and levels, and record
those that the algorithm uses. -/

/-- A member of a list `𝒫_j`: a vector with its leading index. -/
abbrev Led : Type := Fin T.mb × T.ZV
/-- The pair `(k, c)` stands for `k w_l^(0) + c`. -/
abbrev Sym : Type := ℤ × T.ZV
/-- The record of an iteration: the signs, the pair `(i₀, φ)`, the vectors, the query and the answer. -/
structure Entry : Type where
  signs : Fin m → Bool
  pair : Fin m × (Fin m → ZMod q)
  vectors : Fin m → T.Sym
  query : Matrix (Fin n) (Fin m) (ZMod q)
  answer : Option (Fin m → ℤ)
/-- The state of an attempt: the number of stages that have succeeded, `v = w - w_l^(0)`, the records. -/
abbrev Att : Type := ℕ × T.ZV × List T.Entry
/-- The records of the attempts: the index, the batch, the last state. -/
abbrev Log : Type := List (Fin T.mb × ℕ × T.Att)
/-- The records of a run: the last level that is complete, the last list, the records. -/
abbrev State : Type := ℕ × List T.Led × T.Log

/-- The vectors `ψ_t ς_t y_t + φ_t q^(d-τ) w`. -/
@[expose]
noncomputable def syms (τ : ℕ) (y : Fin m → T.ZV) (v : T.ZV) (ς : Fin m → Bool) (x : Fin m × (Fin m → ZMod q)) :
    Fin m → T.Sym :=
  fun t => ((x.2 t).val * q ^ (T.d - τ), T.coef τ ς x.1 t • y t + ((x.2 t).val * q ^ (T.d - τ) : ℤ) • v)

/-- The instance that consists of the elements `𝐚(c_t)`. -/
@[expose]
def inst (E : T.Sym → Fin n → ZMod q) (c : Fin m → T.Sym) : Matrix (Fin n) (Fin m) (ZMod q) := of fun i t => E (c t) i

open Classical in
/-- The state after an iteration. -/
@[expose] noncomputable def next (τ : ℕ) (y : Fin m → T.ZV) (s : T.Att) (e : T.Entry) : T.Att :=
  (e.answer.filter (Hits T.bsq e.pair e.query)).elim (s.1, s.2.1, e :: s.2.2) fun z =>
    (s.1 + 1, s.2.1 + T.gain τ y e.signs e.pair.1 z, e :: s.2.2)

/-- The vectors of a list. -/
abbrev vectors (P : List T.Led) : List T.ZV := P.map (·.2)

@[expose, inherit_doc tupleAt]
noncomputable def tuple (P : List T.Led) (β s : ℕ) : Fin m → T.ZV := T.tupleAt (T.vectors P) β s

/-- The attempt for an index of level `j` succeeds. -/
@[expose] def Wins (j : ℕ) (s : T.Att) : Prop := s.1 = T.d ∧ T.normHat s.2.1 ≤ T.ϑ * q ^ 2 * T.R (j - 1)

/-- The vector `k w_l^(0) + c`. -/
@[expose] noncomputable def lift (j : ℕ) (l : Fin T.mb) (x : T.Sym) : T.ZV := x.1 • T.start j l + x.2

/-- What is kept of the result `w_l^(0) + v`. -/
@[expose] noncomputable def result (j : ℕ) (l : Fin T.mb) (v : T.ZV) : T.ZV := T.kept j (T.start j l + v)

open Classical in
/-- The list and the records after an attempt. -/
@[expose]
noncomputable def record (j : ℕ) (l : Fin T.mb) (s : List T.Led × T.Log) (o : ℕ × T.Att) : List T.Led × T.Log :=
  (if T.Wins j o.2 then s.1 ++ [(l, T.result j l o.2.2.1)] else s.1, (l, o) :: s.2)

/-- The state after level `j`. -/
@[expose]
noncomputable def close (j : ℕ) (o : List T.Led × T.Log) : T.State := (if o.1.length = T.target j then j else j - 1, o)

/-- The list `𝒫₀`. -/
@[expose] noncomputable def first : List T.Led := (T.indices 0).map fun l => (l, Pi.single l (q ^ (T.E 0 - 1)))

/-- The output. -/
@[expose]
noncomputable def output (s : T.State) : Option T.ZV := if s.1 = T.js + 1 then (T.vectors s.2.1).head? else none

section
variable [NeZero m] [NeZero q] (𝒪 : SisOrc n m q)

variable (E : T.Sym → Fin n → ZMod q)

/-- An iteration. -/
@[expose] noncomputable def iterLaw (τ : ℕ) (y : Fin m → T.ZV) (s : T.Att) : PMF T.Att :=
  (uniformLaw (Fin m → Bool)).bind fun ς => (pairLaw m q).bind fun x =>
    (𝒪 (T.inst E (T.syms τ y s.2.1 ς x))).map fun o =>
      T.next τ y s ⟨ς, x, T.syms τ y s.2.1 ς x, T.inst E (T.syms τ y s.2.1 ς x), o⟩

/-- The iteration for the tuple number `i` is performed if the stages before its stage have succeeded, and its own has
not yet. -/
@[expose] noncomputable def stepLaw (P : List T.Led) (β i : ℕ) (s : T.Att) : PMF T.Att :=
  if s.1 + 1 = T.stage i then T.iterLaw 𝒪 E (T.stage i) (T.tuple P β i) s else .pure s

/-- The iterations for the first `k` tuples of a batch. -/
@[expose] noncomputable def batchLaw (P : List T.Led) (β k : ℕ) : PMF T.Att :=
  (List.range k).foldlM (fun s i => T.stepLaw 𝒪 E P β i s) (0, 0, [])

/-- An attempt. -/
@[expose] noncomputable def attLaw (P : List T.Led) : PMF (ℕ × T.Att) :=
  (uniformBelow T.μ).bind fun β => (T.batchLaw 𝒪 E P β T.a).map (β, ·)

variable (ev : T.ZV → Fin n → ZMod q)

/-- The attempt for `l` is made if further results are needed. -/
@[expose]
noncomputable def tryLaw (P : List T.Led) (j : ℕ) (l : Fin T.mb) (s : List T.Led × T.Log) : PMF (List T.Led × T.Log) :=
  if s.1.length < T.target j then (T.attLaw 𝒪 (ev ∘ T.lift j l) P).map (T.record j l s) else .pure s

/-- The attempts for the indices in `L`. -/
@[expose]
noncomputable def levelLaw (P : List T.Led) (j : ℕ) (log : T.Log) (L : List (Fin T.mb)) : PMF (List T.Led × T.Log) :=
  L.foldlM (fun s l => T.tryLaw 𝒪 ev P j l s) ([], log)

/-- Level `j` is run if level `j - 1` is complete. -/
@[expose] noncomputable def roundLaw (j : ℕ) (s : T.State) : PMF T.State :=
  if s.1 + 1 = j then (T.levelLaw 𝒪 ev s.2.1 j s.2.2 (T.indices j)).map (T.close j) else .pure s

/-- The levels `0, …, k`. -/
@[expose] noncomputable def runLaw (k : ℕ) : PMF T.State :=
  (List.range' 1 k).foldlM (fun s j => T.roundLaw 𝒪 ev j s) (0, T.first, [])

/-- The distribution of the records of a run on the input `a`. -/
@[expose] noncomputable def kernel (a : Input n T.modulus) : PMF T.State := T.runLaw 𝒪 (a.read q) (T.js + 1)

end

/-! ### The distributions of the random choices -/

variable {𝒪 : SisOrc n m q}

theorem dist_signText : (signText n m q).Dist (idealLaws n 𝒪) (uniformLaw _) := by
  refine ((Law.tab fun _ => dist_pick 2).bind fun _ _ => .step _).congr ?_
  rw [← PMF.pi_uniform, ← map_uniformBelow (f := fun w => decide (w = 1)) two_ne_zero (by decide),
    ← PMF.map_pi]
  rfl

theorem mem_units {u : ℕ} : u ∈ units q ↔ u < q ∧ IsUnit (u : ZMod q) := by simp [units, ZMod.isUnit_iff_coprime]

theorem length_units_pos [NeZero q] : 0 < (units q).length :=
  List.length_pos_of_mem (mem_units.2 ⟨(1 : ZMod q).val_lt, by simp⟩)

theorem map_uniformBelow_units [NeZero q] :
    ((uniformBelow (units q).length).map fun u => ((units q).getD u 0 : ZMod q)) = unitLaw q := by
  have entry {u} (h : u < (units q).length) : (units q)[u] < q ∧ IsUnit ((units q)[u] : ZMod q) :=
    mem_units.1 (List.getElem_mem h)
  rw [unitLaw_eq, uniformBelow_eq_uniformOnSet length_units_pos]
  refine PMF.map_uniformOnSet_of_bijOn ⟨0, Finset.mem_range.2 length_units_pos⟩ ⟨fun u hu => ?_,
    fun u hu u' hu' e => ?_, fun x hx => ?_⟩
  · simpa [Finset.mem_range.1 hu] using (entry (Finset.mem_range.1 hu)).2
  · rw [Finset.mem_coe, Finset.mem_range] at hu hu'
    simp only [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hu', ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (entry hu).1, Nat.mod_eq_of_lt (entry hu').1] at e
    exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).1 e
  · obtain ⟨u, hu, e⟩ := List.getElem_of_mem (mem_units.2 ⟨x.val_lt, by simpa using hx⟩)
    exact ⟨u, Finset.mem_range.2 hu, by simp [hu, e]⟩

private theorem dist_entryText [NeZero q] (unit : Bool) :
    (entryText n m q (units q) unit).Dist (idealLaws n 𝒪) (if unit then unitLaw q else uniformLaw _) := by
  cases unit
  exacts [((dist_pick _).map _).congr (map_uniformBelow_zmod q), ((dist_pick _).map _).congr map_uniformBelow_units]

theorem dist_pairText [NeZero m] [NeZero q] : (pairText n m q (units q)).Dist (idealLaws n 𝒪) (pairLaw m q) := by
  refine ((dist_pick m).bind fun i _ => (Law.tab fun _ => dist_entryText _).bind fun _ _ => .step _).congr ?_
  have index : (uniformBelow m).map (Fin.ofNat m) = uniformLaw (Fin m) :=
    map_uniformBelow (NeZero.ne m) (by simp)
  rw [pairLaw_eq, ← index, PMF.bind_map]
  refine congrArg _ (funext fun i => congrArg (PMF.map _ <| PMF.pi ·) (funext fun t => ?_))
  simp [Function.update_apply]

/-! ## The states that occur, whatever the oracle answers -/

/-- The tuple number `i` is passed over, or an iteration is performed for it. -/
@[expose] def Step (E : T.Sym → Fin n → ZMod q) (P : List T.Led) (β i : ℕ) (s s' : T.Att) : Prop :=
  s' = s ∨ s.1 + 1 = T.stage i ∧ ∃ ς x o, IsUnit (x.2 x.1) ∧
    s' = T.next (T.stage i) (T.tuple P β i) s ⟨ς, x, T.syms (T.stage i) (T.tuple P β i) s.2.1 ς x,
      T.inst E (T.syms (T.stage i) (T.tuple P β i) s.2.1 ς x), o⟩

/-- The states of an attempt after `k` tuples. -/
inductive Batch (E : T.Sym → Fin n → ZMod q) (P : List T.Led) (β : ℕ) : ℕ → T.Att → Prop
  | zero : Batch E P β 0 (0, 0, [])
  | succ {k s s'} : Batch E P β k s → T.Step E P β k s s' → Batch E P β (k + 1) s'

/-- The states of level `j` after the indices in `L`. -/
inductive Lev (ev : T.ZV → Fin n → ZMod q) (P : List T.Led) (j : ℕ) (log : T.Log) :
    List (Fin T.mb) → List T.Led × T.Log → Prop
  | nil : Lev ev P j log [] ([], log)
  | skip {L l s} : Lev ev P j log L s → Lev ev P j log (L ++ [l]) s
  | attempt {L l s β s'} : Lev ev P j log L s → s.1.length < T.target j → β < T.μ →
      T.Batch (ev ∘ T.lift j l) P β T.a s' → Lev ev P j log (L ++ [l]) (T.record j l s (β, s'))

/-- The states after level `k`. -/
inductive Run (ev : T.ZV → Fin n → ZMod q) : ℕ → T.State → Prop
  | zero : Run ev 0 (0, T.first, [])
  | skip {k s} : Run ev k s → Run ev (k + 1) s
  | round {k s o} : Run ev k s → s.1 = k → T.Lev ev s.2.1 (k + 1) s.2.2 (T.indices (k + 1)) o →
      Run ev (k + 1) (T.close (k + 1) o)

/-- The pairs `(k, c)` in the records of an attempt. -/
@[expose] def readsAtt (s : T.Att) : Set T.Sym := {c | ∃ e ∈ s.2.2, ∃ t, e.vectors t = c}

/-- The vectors `c` for which `𝐚(c)` is used. -/
@[expose] def reads (log : T.Log) : Set T.ZV := {c | ∃ x ∈ log, ∃ k ∈ T.readsAtt x.2.2, T.lift (T.level x.1) x.1 k = c}

/-- Property (a), apart from `q 𝐚(y) = 0`, of a member of a list of level `j`. -/
structure Member (j : ℕ) (y : T.Led) : Prop where
  level : T.level y.1 = j
  dvd : ∀ l, (q : ℤ) ^ (T.E j - 1) ∣ y.2 l
  lead : y.2 y.1 = q ^ (T.E j - 1)
  vanish : ∀ l : Fin T.mb, l ≠ y.1 → j ≤ T.level l → y.2 l = 0
  norm : T.normHat y.2 ≤ T.R j

/-- A list of level `j`, sorted by the leading indices. -/
structure Shape (j : ℕ) (P : List T.Led) : Prop where
  sorted : P.Pairwise (·.1 < ·.1)
  member : ∀ y ∈ P, T.Member j y

/-- A complete list of a level `j ≤ j_*`. -/
structure Ready (j : ℕ) (P : List T.Led) : Prop extends T.Shape j P where
  valid : T.Valid
  len : P.length = T.p
  le : j ≤ T.js

/-- The vectors that vanish at the levels above `j` and have entries in `q^(E_j) ℤ` at level `j`. -/
@[expose] def low (j : ℕ) : AddSubgroup T.ZV where
  carrier := {c | ∀ l : Fin T.mb, (j < T.level l → c l = 0) ∧ (T.level l = j → (q : ℤ) ^ T.E j ∣ c l)}
  add_mem' h h' l := ⟨fun e => by simp [(h l).1 e, (h' l).1 e], fun e => ((h l).2 e).add ((h' l).2 e)⟩
  zero_mem' l := by simp
  neg_mem' h l := ⟨fun e => by simp [(h l).1 e], fun e => ((h l).2 e).neg_right⟩

/-- The vectors in `q^(E_j) ℤ^I` that vanish at the levels from `j` on. -/
@[expose] def under (j : ℕ) : AddSubgroup T.ZV where
  carrier := {c | (∀ l, (q : ℤ) ^ T.E j ∣ c l) ∧ ∀ l : Fin T.mb, j ≤ T.level l → c l = 0}
  add_mem' h h' := ⟨fun l => (h.1 l).add (h'.1 l), fun l e => by simp [h.2 l e, h'.2 l e]⟩
  zero_mem' := by simp
  neg_mem' h := ⟨fun l => (h.1 l).neg_right, fun l e => by simp [h.2 l e]⟩

/-- The vectors that vanish at the indices in `S`. -/
@[expose] def vanish (S : Set (Fin T.mb)) : AddSubgroup T.ZV where
  carrier := {c | ∀ l ∈ S, c l = 0}
  add_mem' h h' l e := by simp [h l e, h' l e]
  zero_mem' l := by simp
  neg_mem' h l e := by simp [h l e]

/-- The pair `c` is `φ q^(d-τ) w_l^(τ-1)` up to a vector of `Z`, for a stage `τ ≤ i + 1`. -/
@[expose] def ReadAt (Z : AddSubgroup T.ZV) (i : ℕ) (w : ℕ → T.ZV) (c : T.Sym) : Prop :=
  ∃ (τ : ℕ) (φ : ℤ), 1 ≤ τ ∧ τ ≤ i + 1 ∧ τ ≤ T.d ∧ c.1 = φ * q ^ (T.d - τ) ∧ c.2 - c.1 • w (τ - 1) ∈ Z

/-- `w i` is `w_l^(i) - w_l^(0)`, and the `v i` are integer linear combinations of vectors of the list (in `Z`). -/
structure Stages (Z : AddSubgroup T.ZV) (s : T.Att) (w v : ℕ → T.ZV) : Prop where
  zero : w 0 = 0
  last : w s.1 = s.2.1
  step : ∀ i, 1 ≤ i → i ≤ s.1 → (q : ℤ) ^ (T.d - i) • (w i - w (i - 1)) = v i
  mem : ∀ i, 1 ≤ i → i ≤ s.1 → v i ∈ Z
  reads : ∀ c ∈ T.readsAtt s, T.ReadAt Z s.1 w c

variable {T} {E : T.Sym → Fin n → ZMod q} {ev : T.ZV → Fin n → ZMod q} {P : List T.Led} {β k j : ℕ} {s : T.Att}
  {log : T.Log} {L : List (Fin T.mb)} {o : List T.Led × T.Log} {S : T.State}

/-! ## Vectors -/

theorem normHat_eq (c : T.ZV) : (T.normHat c : ℝ) = ‖hat T.width c‖ ^ 2 := by
  simp [normHat, hat, EuclideanSpace.norm_sq_eq, mul_pow, -Rat.norm_cast_real]

theorem normHat_start_add {l : Fin T.mb} {v : T.ZV} (h : v l = 0) (j) :
    T.normHat (T.start j l + v) = (q ^ T.E j * T.width l) ^ 2 + T.normHat v := by
  simp only [normHat, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  rw [Finset.sum_congr rfl (g := fun l => (v l * T.width l) ^ 2) fun b hb => by simp [start, Finset.ne_of_mem_erase hb]]
  simp [start, h]

theorem normHat_smul (k : ℤ) (c : T.ZV) : T.normHat (k • c) = k ^ 2 * T.normHat c := by
  simp [normHat, Finset.mul_sum, mul_pow, mul_assoc]

theorem smul_shrink {y : T.ZV} {i k : ℕ} (h : ∀ l, (q : ℤ) ^ k ∣ y l) (le : i ≤ k) : (q : ℤ) ^ i • T.shrink i y = y :=
  funext fun l => Int.mul_ediv_cancel' ((pow_dvd_pow _ le).trans (h l))

theorem dvd_start (j) (l l' : Fin T.mb) : (q : ℤ) ^ T.E j ∣ T.start j l l' := by
  rw [start, Pi.single_apply]
  split_ifs <;> simp

theorem abs_coef_le (τ ς i t) : |T.coef τ ς i t| ≤ 1 := by
  unfold coef
  split_ifs <;> simp

section
variable {r : Fin m → ℚ}

theorem hat_add (c c' : Fin m → ℤ) : hat r (c + c') = hat r c + hat r c' := by
  ext
  simp [hat, add_mul]

theorem hat_smul (k : ℤ) (c : Fin m → ℤ) : hat r (k • c) = (k : ℝ) • hat r c := by
  ext
  simp [hat, mul_assoc]

theorem hat_sum {ι : Type} (s : Finset ι) (c : ι → Fin m → ℤ) : hat r (∑ i ∈ s, c i) = ∑ i ∈ s, hat r (c i) := by
  ext
  simp [hat, Finset.sum_mul]

end

/-! ## The iterations of an attempt -/

theorem lift_syms (j l τ y v ς x t) : T.lift j l (T.syms τ y v ς x t) =
    T.coef τ ς x.1 t • y t + ((x.2 t).val * q ^ (T.d - τ) : ℤ) • (T.start j l + v) := by
  simp only [lift, syms, smul_add]
  abel

theorem inst_syms (a : Input n T.modulus) (j l τ y v ς x) :
    T.inst (a.read q ∘ T.lift j l) (T.syms τ y v ς x) = T.queryOf a τ (T.start j l + v) y ς x := by
  simp only [inst, queryOf, Function.comp, lift_syms]

open Classical in
theorem next_cases (τ : ℕ) (y : Fin m → T.ZV) (s : T.Att) (e : T.Entry) : T.next τ y s e = (s.1, s.2.1, e :: s.2.2) ∨
    ∃ z, e.answer = some z ∧ Hits T.bsq e.pair e.query z ∧
      T.next τ y s e = (s.1 + 1, s.2.1 + T.gain τ y e.signs e.pair.1 z, e :: s.2.2) := by
  unfold next
  cases h : e.answer.filter (Hits T.bsq e.pair e.query) with
  | none => exact .inl rfl
  | some z =>
    obtain ⟨answer, hit⟩ := Option.filter_eq_some_iff.1 h
    exact .inr ⟨z, answer, by simpa using hit, rfl⟩

theorem next_log (τ : ℕ) (y : Fin m → T.ZV) (s : T.Att) (e : T.Entry) : (T.next τ y s e).2.2 = e :: s.2.2 := by
  rcases next_cases τ y s e with h | ⟨_, -, -, h⟩ <;> rw [h]

theorem readsAtt_cons (i : ℕ) (v : T.ZV) (e : T.Entry) (s : T.Att) :
    T.readsAtt (i, v, e :: s.2.2) = Set.range e.vectors ∪ T.readsAtt s := by
  ext c
  simp [readsAtt]

theorem readsAtt_next (τ : ℕ) (y : Fin m → T.ZV) (s : T.Att) (e : T.Entry) :
    T.readsAtt (T.next τ y s e) = Set.range e.vectors ∪ T.readsAtt s := by
  rcases next_cases τ y s e with h | ⟨_, -, -, h⟩ <;> rw [h, readsAtt_cons]

/-- The iteration for a tuple is not performed, or it fails, or it succeeds. -/
@[elab_as_elim]
theorem Batch.induct {motive : ∀ k s, T.Batch E P β k s → Prop} (zero : motive 0 (0, 0, []) .zero)
    (idle : ∀ k s h h', motive k s h → motive (k + 1) s h')
    (miss : ∀ k s h ς x A o h', s.1 + 1 = T.stage k → motive k s h → motive (k + 1)
      (s.1, s.2.1, ⟨ς, x, T.syms (T.stage k) (T.tuple P β k) s.2.1 ς x, A, o⟩ :: s.2.2) h')
    (hit : ∀ k s h ς x z o h', s.1 + 1 = T.stage k →
      Hits T.bsq x (T.inst E (T.syms (T.stage k) (T.tuple P β k) s.2.1 ς x)) z → motive k s h →
      motive (k + 1) (s.1 + 1, s.2.1 + T.gain (T.stage k) (T.tuple P β k) ς x.1 z,
        ⟨ς, x, T.syms (T.stage k) (T.tuple P β k) s.2.1 ς x,
          T.inst E (T.syms (T.stage k) (T.tuple P β k) s.2.1 ς x), o⟩ :: s.2.2) h')
    {k s} (h : T.Batch E P β k s) : motive k s h := by
  induction h with
  | zero => exact zero
  | @succ k s s' h step ih =>
    have h' := h.succ step
    change motive _ _ h'
    obtain rfl | ⟨stage, ς, x, o, -, rfl⟩ := step
    · exact idle k _ h h' ih
    revert h'
    rcases next_cases _ _ s _ with e | ⟨z, -, hz, e⟩ <;> rw [e] <;> intro h'
    exacts [miss k s h ς x _ o h' stage ih, hit k s h ς x z o h' stage hz ih]

theorem Batch.mono (h : T.Batch E P β k s) {k'} (le : k ≤ k') : T.Batch E P β k' s := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.succ (.inl rfl)

theorem Batch.mem (h : T.Batch E P β k s) {Z : AddSubgroup T.ZV}
    (hZ : ∀ i < k, ∀ t, T.tuple P β i t ∈ Z ∧ T.shrink (T.d - T.stage i) (T.tuple P β i t) ∈ Z) :
    s.2.1 ∈ Z ∧ ∀ c ∈ T.readsAtt s, c.2 ∈ Z := by
  have read {k} {s : T.Att} {ς x} (hy : ∀ t, T.tuple P β k t ∈ Z) (ih : s.2.1 ∈ Z ∧ ∀ c ∈ T.readsAtt s, c.2 ∈ Z) :
      ∀ c ∈ Set.range (T.syms (T.stage k) (T.tuple P β k) s.2.1 ς x) ∪ T.readsAtt s, c.2 ∈ Z := by
    rintro _ (⟨t, rfl⟩ | hc)
    exacts [Z.add_mem (Z.zsmul_mem (hy t) _) (Z.zsmul_mem ih.1 _), ih.2 _ hc]
  induction h using Batch.induct with
  | zero => exact ⟨Z.zero_mem, by simp [readsAtt]⟩
  | idle k s _ _ ih => exact ih fun i hi => hZ i (by omega)
  | miss k s _ ς x A o _ _ ih =>
    have ih := ih fun i hi => hZ i (by omega)
    exact ⟨ih.1, readsAtt_cons .. ▸ read (fun t => (hZ k (by omega) t).1) ih⟩
  | hit k s _ ς x z o _ _ _ ih =>
    have ih := ih fun i hi => hZ i (by omega)
    have gain : T.gain (T.stage k) (T.tuple P β k) ς x.1 z ∈ Z :=
      Z.sum_mem fun t _ => Z.zsmul_mem (hZ k (by omega) t).2 _
    exact ⟨Z.add_mem ih.1 gain, readsAtt_cons .. ▸ read (fun t => (hZ k (by omega) t).1) ih⟩

theorem Batch.le (hT : T.Valid) (h : T.Batch E P β k s) (hk : k ≤ T.a) :
    s.1 ≤ T.d ∧ s.1 ≤ T.stage k ∧ s.2.2.length ≤ k := by
  have mono (k) : T.stage k ≤ T.stage (k + 1) := Nat.succ_le_succ (Nat.div_le_div_right k.le_succ)
  induction h using Batch.induct with
  | zero => simp
  | idle k s _ _ ih => grind
  | miss k s _ ς x A o _ _ ih => grind
  | hit k s _ ς x z o _ stage _ ih =>
    obtain ⟨-, le, -⟩ := hT.stage_mem (show k < T.a by omega)
    grind

/-- PAPER. P02 (11.2): `w i` is the vector after `i ≤ t = τ_l` stages, and `w i - w (i - 1) = q^(-(d-i)) v i`. -/
theorem read_eq {V : Type} [AddCommGroup V] {q d t τ : ℕ} {w v : ℕ → V} (ht : t ≤ d)
    (h : ∀ i, 1 ≤ i → i ≤ t → (q : ℤ) ^ (d - i) • (w i - w (i - 1)) = v i) (h₁ : 1 ≤ τ) (h₂ : τ ≤ t + 1) :
    (q : ℤ) ^ (d - τ) • w t - (q : ℤ) ^ (d - τ) • w (τ - 1) = ∑ i ∈ Finset.Icc τ t, (q : ℤ) ^ (i - τ) • v i := by
  induction t with
  | zero =>
    obtain rfl : τ = 1 := by omega
    simp
  | succ t ih =>
    obtain rfl | lt := h₂.eq_or_lt
    · simp
    have last : (q : ℤ) ^ (t + 1 - τ) • v (t + 1) = (q : ℤ) ^ (d - τ) • (w (t + 1) - w t) := by
      rw [← h _ (by omega) le_rfl, smul_smul, ← pow_add, show t + 1 - τ + (d - (t + 1)) = d - τ by omega]
      rfl
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega) (fun i a b => h i a (by omega)) (by omega), last, smul_sub]
    abel

section
variable {Z : AddSubgroup T.ZV} {w v : ℕ → T.ZV}

/-- The iterations of the stage `τ` are performed with `w (τ - 1)`. -/
private theorem Stages.read (h : T.Stages Z s w v) {τ y} (stage : s.1 + 1 = τ) (le : τ ≤ T.d) (hy : ∀ t, y t ∈ Z)
    (ς x) : ∀ c ∈ Set.range (T.syms τ y s.2.1 ς x) ∪ T.readsAtt s, T.ReadAt Z s.1 w c := by
  rintro _ (⟨t, rfl⟩ | hc)
  · subst stage
    refine ⟨_, _, by omega, le_rfl, le, rfl, ?_⟩
    simpa [syms, h.last] using Z.zsmul_mem (hy t) _
  · exact h.reads _ hc

private theorem Stages.succ (h : T.Stages Z s w v) {g u : T.ZV} {log'} (hu : (q : ℤ) ^ (T.d - (s.1 + 1)) • g = u)
    (mem : u ∈ Z) (reads : ∀ c ∈ T.readsAtt (s.1 + 1, s.2.1 + g, log'), T.ReadAt Z s.1 w c) :
    T.Stages Z (s.1 + 1, s.2.1 + g, log') (Function.update w (s.1 + 1) (s.2.1 + g))
    (Function.update v (s.1 + 1) u) := by
  refine ⟨by simp [h.zero], Function.update_self .., fun i pos le => ?_, fun i pos le => ?_, fun c hc => ?_⟩
  · obtain rfl | lt := le.eq_or_lt
    · simp [h.last, hu]
    · replace lt : i ≤ s.1 := Nat.le_of_lt_succ lt
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.step i pos lt
  · obtain rfl | lt := le.eq_or_lt
    · simpa using mem
    · rw [Function.update_of_ne lt.ne]
      exact h.mem i pos (Nat.le_of_lt_succ lt)
  · obtain ⟨τ, φ, pos, le, le', fst, snd⟩ := reads c hc
    exact ⟨τ, φ, pos, le.trans (Nat.le_succ _), le', fst, by rwa [Function.update_of_ne (by omega)]⟩

variable (hT : T.Valid) (h : T.Batch E P β k s) (hk : k ≤ T.a)
  (hZ : ∀ i < k, ∀ t, T.tuple P β i t ∈ Z ∧ ∀ l, (q : ℤ) ^ (T.d - 1) ∣ T.tuple P β i t l)
include hT h hk hZ

private theorem Batch.exists_stages : ∃ w v, T.Stages Z s w v := by
  induction h using Batch.induct with
  | zero => exact ⟨0, 0, rfl, rfl, by omega, by omega, by simp [readsAtt]⟩
  | idle k s _ _ ih => exact ih (by omega) fun i hi => hZ i (by omega)
  | miss k s _ ς x A o _ stage ih =>
    obtain ⟨w, v, ih⟩ := ih (by omega) fun i hi => hZ i (by omega)
    have read := ih.read stage (hT.stage_mem hk).2.1 (fun t => (hZ k (by omega) t).1) ς x
    exact ⟨w, v, { ih with reads := readsAtt_cons .. ▸ read }⟩
  | hit k s _ ς x z o _ stage _ ih =>
    obtain ⟨w, v, ih⟩ := ih (by omega) fun i hi => hZ i (by omega)
    have read := ih.read stage (hT.stage_mem hk).2.1 (fun t => (hZ k (by omega) t).1) ς x
    have scaled : (q : ℤ) ^ (T.d - (s.1 + 1)) • T.gain (T.stage k) (T.tuple P β k) ς x.1 z =
        ∑ t, (T.coef (T.stage k) ς x.1 t * z t) • T.tuple P β k t := by
      rw [stage, gain, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [smul_comm, smul_shrink (hZ k (by omega) t).2 (by omega)]
    exact ⟨_, _, ih.succ scaled (Z.sum_mem fun t _ => Z.zsmul_mem (hZ k (by omega) t).1 _) (readsAtt_cons .. ▸ read)⟩

/-- The vectors of an attempt satisfy the hypothesis of (11.2), and hence (11.2). -/
theorem Batch.stages : ∃ w v, T.Stages Z s w v ∧ ∀ τ, 1 ≤ τ → τ ≤ s.1 + 1 →
    (q : ℤ) ^ (T.d - τ) • w s.1 - (q : ℤ) ^ (T.d - τ) • w (τ - 1) = ∑ i ∈ Finset.Icc τ s.1, (q : ℤ) ^ (i - τ) • v i :=
  have ⟨w, v, stages⟩ := h.exists_stages hT hk hZ
  ⟨w, v, stages, fun _ => read_eq (h.le hT hk).1 stages.step⟩

/-- The consequence of (11.2) that is used. -/
theorem Batch.read : (q : ℤ) ^ (T.d - 1) • s.2.1 ∈ Z ∧ ∀ c ∈ T.readsAtt s, T.ReadAt Z s.1 (fun _ => s.2.1) c := by
  obtain ⟨w, v, stages, identity⟩ := h.stages hT hk hZ
  have diff τ (pos : 1 ≤ τ) (le : τ ≤ s.1 + 1) :
      (q : ℤ) ^ (T.d - τ) • s.2.1 - (q : ℤ) ^ (T.d - τ) • w (τ - 1) ∈ Z := by
    rw [← stages.last, identity τ pos le]
    refine Z.sum_mem fun i hi => Z.zsmul_mem ?_ _
    rw [Finset.mem_Icc] at hi
    exact stages.mem i (pos.trans hi.1) hi.2
  refine ⟨by simpa [stages.zero] using diff 1 le_rfl (by omega), fun c hc => ?_⟩
  obtain ⟨τ, φ, pos, le, le', fst, snd⟩ := stages.reads c hc
  refine ⟨τ, φ, pos, le, le', fst, ?_⟩
  convert Z.sub_mem snd (Z.zsmul_mem (diff τ pos le) φ) using 1
  rw [fst, mul_smul, mul_smul, smul_sub]
  abel

end

/-! ## The lists -/

theorem Valid.stage_of_mem_positions (hT : T.Valid) {τ s} (pos : 1 ≤ τ) (hs : s ∈ T.positions τ) : T.stage s = τ := by
  have le : (if τ < T.d then T.a₀ else 1) ≤ T.a₀ := by split_ifs <;> grind [hT.a₀_pos]
  rw [hT.stage_of_mem_range' le hs, Nat.sub_add_cancel pos]

theorem Valid.mem_positions (hT : T.Valid) {i s} (hi : i < T.d) (hs : s ∈ T.positions (1 + i)) :
    i * T.a₀ ≤ s ∧ s + 1 ≤ min ((i + 1) * T.a₀) T.a := by
  have early (lt : 1 + i < T.d) : (i + 1) * T.a₀ ≤ (T.d - 1) * T.a₀ := Nat.mul_le_mul_right _ (by omega)
  have last (ge : ¬1 + i < T.d) : i * T.a₀ = (T.d - 1) * T.a₀ := by rw [show i = T.d - 1 by omega]
  rw [positions, List.mem_range'_1, Nat.add_sub_cancel_left] at hs
  rw [a, add_mul, one_mul] at *
  grind [hT.a₀_pos]

/-- The tuples of a batch are numbered by the pairs `(τ, i)`. -/
theorem Valid.range_a (hT : T.Valid) : List.range T.a = (List.range' 1 T.d).flatMap T.positions := by
  have early (k) (hk : k < T.d) : List.range (k * T.a₀) = (List.range' 1 k).flatMap T.positions := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range'_1_concat, List.flatMap_append, ← ih (by omega), add_mul, one_mul, List.range_add]
      simp [positions, add_comm 1, hk, List.range'_eq_map_range]
  obtain ⟨e, he⟩ : ∃ e, T.d = e + 1 := ⟨T.d - 1, by grind [hT.two_le_d]⟩
  rw [he, List.range'_1_concat, List.flatMap_append, ← early e (by omega), a, List.range_succ]
  simp [positions, he, add_comm 1]

/-- The positions of the batch number `β`. -/
theorem position_mem {i : ℕ} (hi : i < T.a) (t : Fin m) :
    β * T.a * m ≤ (β * T.a + i) * m + t ∧ (β * T.a + i) * m + t < (β + 1) * T.a * m :=
  ⟨by rw [add_mul]; omega, by nlinarith [t.2, Nat.mul_le_mul_right m hi]⟩

namespace Ready

variable (hP : T.Ready j P) (hβ : β < T.μ) {i : ℕ} (hi : i < T.a) (t : Fin m)
include hP hβ hi

/-- The tuples of a complete list. -/
theorem tuple_eq : ∃ h : (β * T.a + i) * m + t < P.length, T.tuple P β i t = P[(β * T.a + i) * m + t].2 := by
  have lt : (β * T.a + i) * m + t < P.length := by
    rw [hP.len, p, mul_comm T.a]
    exact (position_mem hi t).2.trans_le (by gcongr; exact hβ)
  exact ⟨lt, by simp [tuple, tupleAt, lt]⟩

theorem tuple : ∃ y ∈ P, T.tuple P β i t = y.2 :=
  have ⟨_, e⟩ := hP.tuple_eq hβ hi t
  ⟨_, List.getElem_mem _, e⟩

theorem dvd_tuple (l) : (q : ℤ) ^ (T.d - 1) ∣ T.tuple P β i t l := by
  obtain ⟨y, hy, e⟩ := hP.tuple hβ hi t
  have le : T.d - 1 ≤ T.E j - 1 := by grind [E_succ hP.le]
  exact e ▸ (pow_dvd_pow _ le).trans ((hP.member y hy).dvd l)

end Ready

/-- The leading indices of a list are distinct. -/
theorem Shape.eq_of_lead_eq (hP : T.Shape j P) {i i'} (h : i < P.length) (h' : i' < P.length) (e : P[i].1 = P[i'].1) :
    i = i' := by
  have sorted := List.pairwise_iff_getElem.1 hP.sorted
  rcases lt_trichotomy i i' with lt | eq | gt
  exacts [((sorted _ _ h h' lt).ne e).elim, eq, ((sorted _ _ h' h gt).ne' e).elim]

theorem Valid.pow_E (hT : T.Valid) (hj : j ≤ T.js) : q ^ T.E j = q * q ^ (T.E j - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel (hT.E_pos hj)]

/-- Property (a): the entry of `ŷ` at the leading index, where `y` has `q^(E_j - 1)`, is `1`, or `ϱ₀` if `j = 0`. -/
theorem Valid.lead_mul_width (hT : T.Valid) (hj : j ≤ T.js) {l : Fin T.mb} (hl : T.level l = j) :
    (q : ℚ) ^ (T.E j - 1) * T.width l = if j = 0 then (T.ϱ₀ : ℚ) else 1 := by
  have hq : (q : ℚ) ≠ 0 := mod_cast (two_pos.trans_le hT.two_le_q).ne'
  have pow : (q : ℚ) ^ T.E j = q * q ^ (T.E j - 1) := mod_cast hT.pow_E hj
  rw [width, hl, ite_eq_left hj]
  split_ifs with first
  · rw [← first, pow]
    field_simp
  · rw [pow]
    field_simp

/-- P02 Table 11.1, first row: `ϱ₀` is the norm of `ŷ` for `y ∈ 𝒫₀`. -/
theorem normHat_first (hT : T.Valid) : ∀ y ∈ T.first, T.normHat y.2 = T.ϱ₀ ^ 2 := by
  simp only [first, List.forall_mem_map, mem_indices]
  intro l hl
  have entry : (q : ℚ) ^ (T.E 0 - 1) * T.width l = T.ϱ₀ := hT.lead_mul_width T.js.zero_le hl
  rw [normHat, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  simp [entry]

theorem ready_first (hT : T.Valid) : T.Ready 0 T.first := by
  refine ⟨⟨by simpa [first, List.pairwise_map] using sorted_indices 0, fun y hy => ?_⟩, hT,
    by simp [first, hT.length_indices], T.js.zero_le⟩
  have norm := (normHat_first hT y hy).le
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
  refine ⟨mem_indices.1 hl, fun l' => ?_, by simp, fun l' h _ => Pi.single_eq_of_ne h _, norm⟩
  simp only [Pi.single_apply]
  split_ifs <;> simp

theorem fst_record (l) (s : List T.Led × T.Log) (o : ℕ × T.Att) :
    (T.record j l s o).1 = s.1 ∨ T.Wins j o.2 ∧ (T.record j l s o).1 = s.1 ++ [(l, T.result j l o.2.2.1)] := by
  unfold record
  split_ifs with win
  exacts [.inr ⟨win, rfl⟩, .inl rfl]

namespace Lev

variable (h : T.Lev ev P j log L o)
include h

theorem append (L' : List (Fin T.mb)) : T.Lev ev P j log (L ++ L') o := by
  induction L' using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton L' l ih => exact List.append_assoc .. ▸ ih.skip

/-- The members of the list are results of successful attempts. -/
theorem result : ∀ y ∈ o.1, y.1 ∈ L ∧ ∃ β < T.μ, ∃ s, T.Batch (ev ∘ T.lift j y.1) P β T.a s ∧ T.Wins j s ∧
    y.2 = T.result j y.1 s.2.1 := by
  induction h with
  | nil => simp
  | skip _ ih => exact fun y hy => (ih y hy).imp_left (List.mem_append_left _)
  | @attempt L l s β s' _ _ hβ batch ih =>
    have old (y) (hy : y ∈ s.1) := (ih y hy).imp_left (List.mem_append_left [l])
    rcases fst_record l s (β, s') with e | ⟨win, e⟩ <;> rw [e]
    · exact old
    · exact List.forall_mem_append.2 ⟨old, List.forall_mem_singleton.2 ⟨by simp, β, hβ, s', batch, win, rfl⟩⟩

theorem length_le : o.1.length ≤ T.target j := by
  induction h with
  | nil => simp
  | skip _ ih => exact ih
  | @attempt L l s β s' _ lt _ _ ih =>
    rcases fst_record l s (β, s') with e | ⟨-, e⟩ <;> rw [e]
    exacts [ih, by simpa using lt]

theorem mem_log : ∀ x ∈ o.2, x ∈ log ∨ x.1 ∈ L ∧ x.2.1 < T.μ ∧ T.Batch (ev ∘ T.lift j x.1) P x.2.1 T.a x.2.2 := by
  induction h with
  | nil => simp
  | skip _ ih => grind
  | attempt _ _ _ _ ih =>
    simp only [record, List.forall_mem_cons]
    grind

theorem sorted (hL : L.Pairwise (· < ·)) : o.1.Pairwise (·.1 < ·.1) := by
  induction h with
  | nil => simp
  | skip _ ih => exact ih (List.pairwise_append.1 hL).1
  | @attempt L l s β s' h _ _ _ ih =>
    obtain ⟨hL, -, lt⟩ := List.pairwise_append.1 hL
    rcases fst_record l s (β, s') with e | ⟨-, e⟩ <;> rw [e]
    · exact ih hL
    · refine List.pairwise_append.2 ⟨ih hL, by simp, fun y hy _ mem => ?_⟩
      obtain rfl := List.mem_singleton.1 mem
      exact lt _ (h.result y hy).1 l (by simp)

end Lev

theorem Run.le (h : T.Run ev k S) : S.1 ≤ k := by
  induction h with
  | zero => exact le_rfl
  | skip _ ih => omega
  | round => grind [close]

/-- If level `k + 1` is complete, then it was run, and level `k` is complete. -/
theorem Run.of_complete (h : T.Run ev (k + 1) S) (e : S.1 = k + 1) : ∃ S', T.Run ev k S' ∧ S'.1 = k ∧
    T.Lev ev S'.2.1 (k + 1) S'.2.2 (T.indices (k + 1)) S.2 ∧ S.2.1.length = T.target (k + 1) := by
  cases h with
  | skip h => grind [h.le]
  | round h e' lev => exact ⟨_, h, e', lev, by grind [close]⟩

theorem of_output {w} (e : T.output S = some w) : S.1 = T.js + 1 ∧ ∃ y ∈ S.2.1, y.2 = w := by
  rw [output, Option.ite_none_right_eq_some] at e
  exact ⟨e.1, List.mem_map.1 (List.mem_of_mem_head? e.2)⟩

variable [NeZero q]

theorem dvd_shrink {x : ℤ} {i k r : ℕ} (h : (q : ℤ) ^ r ∣ x) (le : i + k ≤ r) : (q : ℤ) ^ i ∣ x / q ^ k := by
  obtain ⟨c, rfl⟩ := (pow_dvd_pow _ le).trans h
  rw [pow_add, mul_right_comm, Int.mul_ediv_cancel _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))]
  exact dvd_mul_right ..

/-- Property (b): `w - w_l^(0)` lies in `q^(E_j) ℤ^I` and vanishes outside the lower levels. -/
theorem Batch.under (h : T.Batch E P β k s) (hk : k ≤ T.a) (hP : T.Ready j P) (hβ : β < T.μ) :
    s.2.1 ∈ T.under (j + 1) ∧ ∀ c ∈ T.readsAtt s, c.2 ∈ T.under (j + 1) := by
  refine h.mem fun i hi t => ?_
  obtain ⟨y, hy, e⟩ := hP.tuple hβ (hi.trans_le hk) t
  have zero (l : Fin T.mb) (hl : j + 1 ≤ T.level l) : y.2 l = 0 :=
    (hP.member y hy).vanish l (by grind [(hP.member y hy).level]) (by omega)
  have exponent := E_succ hP.le
  obtain ⟨pos, le, -⟩ := hP.valid.stage_mem (hi.trans_le hk)
  rw [e]
  exact ⟨⟨fun l => (pow_dvd_pow _ (by omega)).trans ((hP.member y hy).dvd l), zero⟩,
    fun l => dvd_shrink ((hP.member y hy).dvd l) (by omega), fun l hl => by simp [shrink, zero l hl]⟩

/-- P02, proof of Lemma 11.9: `ŵ_l^(0) = u_l 𝐞_l`. -/
theorem hat_start {l : Fin T.mb} (hl : T.level l = j + 1) :
    hat T.width (T.start (j + 1) l) = EuclideanSpace.single l (if j + 1 ≤ T.js then (q : ℝ) else 1) := by
  have entry := congrArg (Rat.cast (K := ℝ)) (pow_mul_width hl)
  ext i
  obtain rfl | ne := eq_or_ne i l
  · split_ifs at entry ⊢ <;> simpa [hat, start] using entry
  · simp [hat, start, ne]

omit [NeZero q] in
theorem smul_result (hT : T.Valid) {l : Fin T.mb} {v : T.ZV} (h : v ∈ T.under (j + 1)) :
    (if j + 1 ≤ T.js then q else 1 : ℤ) • T.result (j + 1) l v = T.start (j + 1) l + v := by
  unfold result kept
  split_ifs with hj
  · have dvd (l') : (q : ℤ) ^ T.E (j + 1) ∣ (T.start (j + 1) l + v) l' := dvd_add (dvd_start ..) (h.1 l')
    simpa using smul_shrink dvd (hT.E_pos hj)
  · exact one_smul ..

theorem modulus_smul_el (a : Input n T.modulus) (l) : T.modulus l • a.el l = 0 :=
  funext fun _ => exists_toTor_eq.1 ⟨_, rfl⟩

/-- One successful iteration: a solution `z` with `⟨φ, z⟩ ≡ 1` gives a relation between `S` and the `𝐲_t`. -/
private theorem relation {S : Fin n → Tor} {y : Fin m → Fin n → Tor} {ψ : Fin m → ℤ} {φ : Fin m → ZMod q}
    {z : Fin m → ℤ} (hS : q • S = 0) (hy : ∀ t, q • y t = 0) (one : (φ ⬝ᵥ fun t => (z t : ZMod q)) = 1)
    (sol : (of fun i t => ofTor q ((ψ t • y t + ((φ t).val : ℤ) • S) i)) *ᵥ (fun t => (z t : ZMod q)) = 0) :
    S + ∑ t, (ψ t * z t) • y t = 0 := by
  have ann (t) : q • (ψ t • y t + ((φ t).val : ℤ) • S) = 0 := by
    rw [smul_add, smul_comm, hy, smul_comm, hS, smul_zero, smul_zero, add_zero]
  have sum : ∑ t, z t • (ψ t • y t + ((φ t).val : ℤ) • S) = 0 := by
    ext i
    have row := congrArg (toTor q) (congrFun sol i)
    simp only [mulVec, dotProduct, of_apply, map_sum, Pi.zero_apply, map_zero, mul_comm _ (z _ : ZMod q),
      ← zsmul_eq_mul, map_zsmul] at row
    rw [Finset.sum_apply, Pi.zero_apply, ← row]
    exact Finset.sum_congr rfl fun t _ => by rw [toTor_ofTor (congrFun (ann t) i), Pi.smul_apply]
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ ∑ t, z t * (φ t).val - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [sub_eq_zero, dotProduct, mul_comm] using one
  have once : ∑ t, z t • ((φ t).val : ℤ) • S = S := by
    simp only [smul_smul (z _), ← Finset.sum_smul]
    rw [sub_eq_iff_eq_add.1 hc, add_smul, mul_comm, mul_smul, natCast_zsmul, hS, smul_zero, zero_add, one_smul]
  simp only [smul_add, Finset.sum_add_distrib, once] at sum
  simpa only [add_comm, smul_smul, mul_comm] using sum

theorem tor_lift_syms (a : Input n T.modulus) (j l τ y v ς x t) : a.tor (T.lift j l (T.syms τ y v ς x t)) =
    T.coef τ ς x.1 t • a.tor (y t) + ((x.2 t).val : ℤ) • q ^ (T.d - τ) • a.tor (T.start j l + v) := by
  rw [lift_syms, a.tor_add, a.tor_smul, a.tor_smul, mul_smul, ← Nat.cast_pow, natCast_zsmul _ (q ^ _)]

/-- Property (b): `q^(d-i) 𝐚(w) = 0`. -/
theorem Batch.tor_eq_zero {a : Input n T.modulus} {l : Fin T.mb} (hl : T.level l = j + 1)
    (h : T.Batch (a.read q ∘ T.lift (j + 1) l) P β k s) (hk : k ≤ T.a) (hP : T.Ready j P) (hβ : β < T.μ)
    (ann : ∀ y ∈ P, q • a.tor y.2 = 0) : q ^ (T.d - s.1) • a.tor (T.start (j + 1) l + s.2.1) = 0 := by
  induction h using Batch.induct with
  | zero =>
    rw [add_zero, start, a.tor_single, ← Nat.cast_pow, natCast_zsmul, smul_smul, Nat.sub_zero, ← pow_add, add_comm,
      ← modulus_of_level hl, modulus_smul_el]
  | idle k s _ _ ih => exact ih (by omega)
  | miss k s _ ς x A o _ _ ih => exact ih (by omega)
  | hit k s _ ς x z o _ stage hz ih =>
    obtain ⟨-, le, -⟩ := hP.valid.stage_mem hk
    have hS : q • q ^ (T.d - T.stage k) • a.tor (T.start (j + 1) l + s.2.1) = 0 := by
      rw [smul_smul, ← pow_succ', show T.d - T.stage k + 1 = T.d - s.1 by omega, ih (by omega)]
    have hy (t) : q • a.tor (T.tuple P β k t) = 0 := by
      obtain ⟨y, hy, e⟩ := hP.tuple hβ hk t
      exact e ▸ ann y hy
    have gain : q ^ (T.d - T.stage k) • a.tor (T.gain (T.stage k) (T.tuple P β k) ς x.1 z) =
        ∑ t, (T.coef (T.stage k) ς x.1 t * z t) • a.tor (T.tuple P β k t) := by
      rw [← natCast_zsmul, Nat.cast_pow, ← a.tor_smul, gain, Finset.smul_sum, a.tor_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_comm, smul_shrink (hP.dvd_tuple hβ hk t) (by omega), a.tor_smul]
    rw [stage, ← add_assoc, a.tor_add, smul_add, gain]
    refine relation hS hy hz.2.1 ?_
    simpa only [inst, Function.comp, a.read_eq, tor_lift_syms] using hz.1.2.2

omit [NeZero q] in
theorem norm_hat_shrink {y : T.ZV} {i k : ℕ} (h : ∀ l, (q : ℤ) ^ k ∣ y l) (le : i ≤ k) :
    q ^ i * ‖hat T.width (T.shrink i y)‖ = ‖hat T.width y‖ := by
  conv_rhs => rw [← smul_shrink h le, hat_smul, norm_smul]
  simp

private theorem sum_abs_le {b : ℕ} {z : Fin m → ℤ} (hz : √(∑ t, z t ^ 2 : ℤ) ≤ √b) : ∑ t, |(z t : ℝ)| ≤ √m * √b :=
  calc ∑ t, |(z t : ℝ)| ≤ √m * √(∑ t, z t ^ 2 : ℤ) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin m => (1 : ℝ)) fun t => |(z t : ℝ)|
    _ ≤ _ := by gcongr

/-- A stage adds a vector of norm at most `√m β R`, where `R` bounds the norms `‖ŷ_t‖`. -/
theorem Batch.norm_le [NeZero m] (h : T.Batch E P β k s) {R : ℝ}
    (hy : ∀ i < k, ∀ t, ‖hat T.width (T.tuple P β i t)‖ ≤ R ∧ ∀ l, (q : ℤ) ^ (T.d - 1) ∣ T.tuple P β i t l)
    (hk : k ≤ T.a) : ‖hat T.width s.2.1‖ ≤ s.1 * (√m * √T.bsq * R) := by
  induction h using Batch.induct with
  | zero => simp [hat, ← Pi.zero_def]
  | idle k s _ _ ih => exact ih (fun i hi => hy i (by omega)) (by omega)
  | miss k s _ ς x A o _ _ ih => exact ih (fun i hi => hy i (by omega)) (by omega)
  | hit k s _ ς x z o _ stage hz ih =>
    have R0 : 0 ≤ R := (norm_nonneg _).trans (hy k (by omega) 0).1
    have shrunk (t) : ‖hat T.width (T.shrink (T.d - T.stage k) (T.tuple P β k t))‖ ≤ R := by
      obtain ⟨le, dvd⟩ := hy k (by omega) t
      rw [← norm_hat_shrink (i := T.d - T.stage k) dvd (by omega)] at le
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (mod_cast NeZero.pos q))).trans le
    have coef (t) : |(T.coef (T.stage k) ς x.1 t : ℝ)| ≤ 1 := mod_cast abs_coef_le ..
    have gain : ‖hat T.width (T.gain (T.stage k) (T.tuple P β k) ς x.1 z)‖ ≤ √m * √T.bsq * R := by
      grw [gain, hat_sum, norm_sum_le, ← sum_abs_le hz.1.1, Finset.sum_mul]
      gcongr with t
      grw [hat_smul, norm_smul, shrunk, Real.norm_eq_abs, Int.cast_mul, abs_mul, coef, one_mul]
    grw [hat_add, norm_add_le, gain, ih (fun i hi => hy i (by omega)) (by omega), Nat.cast_succ, add_mul, one_mul]

/-- Property (a) for the result of a successful attempt: `q y = w_l^(0) + v`. -/
private theorem member_of_smul {l : Fin T.mb} {y v : T.ZV} (hT : T.Valid) (hj : j + 1 ≤ T.js) (hl : T.level l = j + 1)
    (e : (q : ℤ) • y = T.start (j + 1) l + v) (hv : v ∈ T.under (j + 1)) (norm : T.normHat v ≤ T.ϑ * q ^ 2 * T.R j) :
    T.Member (j + 1) (l, y) := by
  have hq : (q : ℤ) ≠ 0 := NeZero.ne _
  have pow : (q : ℤ) ^ T.E (j + 1) = q * q ^ (T.E (j + 1) - 1) := mod_cast hT.pow_E hj
  have entry (l') : q * y l' = T.start (j + 1) l l' + v l' := congrFun e l'
  refine ⟨hl, fun l' => Int.dvd_of_mul_dvd_mul_left hq ?_, mul_left_cancel₀ hq ?_, fun l' (ne : l' ≠ l) le => ?_, ?_⟩
  · rw [← pow, entry]
    exact dvd_add (dvd_start ..) (hv.1 l')
  · rw [← pow, entry]
    simp [start, hv.2 l hl.ge]
  · simpa [start, ne, hv.2 l' le, NeZero.ne q] using entry l'
  · have sq : (q : ℚ) ^ 2 * T.normHat y = q ^ 2 + T.normHat v := by
      rw [← Int.cast_natCast, ← normHat_smul, e, normHat_start_add (hv.2 l hl.ge), pow_mul_width hl, ite_eq_left hj,
        Int.cast_natCast]
    refine le_of_mul_le_mul_left ?_ (pow_pos (Nat.cast_pos.2 (NeZero.pos q)) 2)
    rw [sq, R]
    linarith

theorem Lev.shape (h : T.Lev ev P (j + 1) log L o) (hP : T.Ready j P) (hj : j + 1 ≤ T.js) (hL : L.Pairwise (· < ·))
    (lev : ∀ l ∈ L, T.level l = j + 1) : T.Shape (j + 1) o.1 := by
  refine ⟨h.sorted hL, fun y hy => ?_⟩
  obtain ⟨mem, β, hβ, s, batch, win, e⟩ := h.result y hy
  have under := (batch.under le_rfl hP hβ).1
  have smul : (q : ℤ) • y.2 = T.start (j + 1) y.1 + s.2.1 :=
    by simpa [hj, ← e] using smul_result (l := y.1) hP.valid under
  exact member_of_smul hP.valid hj (lev _ mem) smul under win.2

theorem Run.ready (hT : T.Valid) (h : T.Run ev k S) (e : S.1 = k) (hk : k ≤ T.js) : T.Ready k S.2.1 := by
  induction k generalizing S with
  | zero =>
    cases h
    exact ready_first hT
  | succ k ih =>
    obtain ⟨S', run, e', lev, len⟩ := h.of_complete e
    have shape := lev.shape (ih run e' (by omega)) hk (sorted_indices _) fun _ => mem_indices.1
    exact ⟨shape, hT, by rwa [target, ite_eq_left hk] at len, hk⟩

/-- A result `w` satisfies `𝐚(w) = 0`. -/
private theorem Lev.tor_result {a : Input n T.modulus} (h : T.Lev (a.read q) P (j + 1) log (T.indices (j + 1)) o)
    (hP : T.Ready j P) (ann : ∀ y ∈ P, q • a.tor y.2 = 0) :
    ∀ y ∈ o.1, (if j + 1 ≤ T.js then q else 1 : ℤ) • a.tor y.2 = 0 := fun y hy => by
  obtain ⟨hl, β, hβ, s, batch, win, e⟩ := h.result y hy
  rw [← a.tor_smul, e, smul_result hP.valid (batch.under le_rfl hP hβ).1]
  simpa [win.1] using batch.tor_eq_zero (mem_indices.1 hl) le_rfl hP hβ ann

/-- Property (a): `q 𝐚(y) = 0`. -/
theorem Run.ann (hT : T.Valid) {a : Input n T.modulus} (h : T.Run (a.read q) k S) (e : S.1 = k) (hk : k ≤ T.js) :
    ∀ y ∈ S.2.1, q • a.tor y.2 = 0 := by
  induction k generalizing S with
  | zero =>
    cases h
    simp only [first, List.forall_mem_map, mem_indices]
    intro l hl
    rw [a.tor_single, ← Nat.cast_pow, natCast_zsmul, smul_smul, ← hT.pow_E hk, ← modulus_smul_el a l, modulus,
      ite_eq_left hl]
  | succ k ih =>
    obtain ⟨S', run, e', lev, -⟩ := h.of_complete e
    simpa [hk] using lev.tor_result (run.ready hT e' (by omega)) (ih run e' (by omega))

theorem Lev.reads_low (h : T.Lev ev P (j + 1) log L o) (hP : T.Ready j P) (lev : ∀ l ∈ L, T.level l = j + 1) :
    ∀ c ∈ T.reads o.2, c ∈ T.reads log ∨ c ∈ T.low (j + 1) ∧ ∀ l ∉ L, T.level l = j + 1 → c l = 0 := by
  rintro _ ⟨x, hx, c, hc, rfl⟩
  refine (h.mem_log x hx).imp (fun h => ⟨x, h, c, hc, rfl⟩) fun ⟨hl, hβ, batch⟩ => ?_
  have entry (l : Fin T.mb) (le : j + 1 ≤ T.level l) : T.lift (T.level x.1) x.1 c l = c.1 * T.start (j + 1) x.1 l := by
    simp [lift, lev _ hl, ((batch.under le_rfl hP hβ).2 c hc).2 l le]
  refine ⟨fun l => ⟨fun lt => ?_, fun e => ?_⟩, fun l ne e => ?_⟩
  · have ne : l ≠ x.1 := by grind
    simp [entry l lt.le, start, ne]
  · exact entry l e.ge ▸ (dvd_start ..).mul_left _
  · have ne : l ≠ x.1 := by grind
    simp [entry l e.ge, start, ne]

/-- P02, proof of Lemma 11.9: the vectors `c` for which `𝐚(c)` is used up to level `k`. -/
theorem Run.reads_low (hT : T.Valid) (h : T.Run ev k S) (hk : k ≤ T.js + 1) : ∀ c ∈ T.reads S.2.2, c ∈ T.low k := by
  have mono {k c} (h : c ∈ T.low k) : c ∈ T.low (k + 1) :=
    fun l => ⟨fun lt => (h l).1 (by omega), fun e => by simp [(h l).1 (by omega)]⟩
  induction h with
  | zero => simp [reads]
  | skip _ ih => exact fun c hc => mono (ih (by omega) c hc)
  | round run e lev ih =>
    intro c hc
    obtain old | new := lev.reads_low (run.ready hT e (by omega)) (fun _ => mem_indices.1) c hc
    exacts [mono (ih (by omega) c old), new.1]

/-- P02 Lemma 11.9 (Correctness): `0 < ‖ζ‖ ≤ h` and `𝐚(w) = 0`, as `ζ_l = 1` and `‖ζ‖² ≤ 1 + ϑ q² R_(j_*) ≤ h²`. -/
theorem Run.sound (hT : T.Valid) {a : Input n T.modulus} (h : T.Run (a.read q) (T.js + 1) S) {w}
    (e : T.output S = some w) : 0 < ‖hat T.width w‖ ∧ ‖hat T.width w‖ ≤ √T.hsq ∧ ∀ i, ∃ z : ℤ, a.eval w i = z := by
  obtain ⟨complete, y, hy, rfl⟩ := of_output e
  obtain ⟨S', run, e', lev, -⟩ := h.of_complete complete
  have hP := run.ready hT e' le_rfl
  have zero : a.tor y.2 = 0 := by simpa using lev.tor_result hP (run.ann hT e' le_rfl) y hy
  obtain ⟨hl, β, hβ, s, batch, win, e⟩ := lev.result y hy
  rw [mem_indices] at hl
  have norm : T.normHat y.2 = 1 + T.normHat s.2.1 := by
    rw [e, result, kept, ite_eq_right (by omega), normHat_start_add ((batch.under le_rfl hP hβ).1.2 _ hl.ge),
      pow_mul_width hl]
    simp
  have nonneg : 0 ≤ T.normHat s.2.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(norm_nonneg _).lt_of_ne' (sq_pos_iff.1 ?_), Real.le_sqrt_of_sq_le ?_, Input.tor_eq_zero.1 zero⟩
  · rw [← normHat_eq, Rat.cast_pos, norm]
    positivity
  · rw [← normHat_eq, Rat.cast_le]
    calc T.normHat y.2 ≤ 1 + T.ϑ * q ^ 2 * T.R T.js := norm ▸ add_le_add_right win.2 _
      _ ≤ 1 + T.ϑ * q ^ 2 * (3 / T.ω) := by grw [hT.R_js_le]
      _ = T.hsq := by rw [hsq]; ring

end QL.P02.Tw
