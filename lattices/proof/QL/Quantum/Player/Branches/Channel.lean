/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.World.Density
public import Crypto.Comp.Loop
public import QL.Machine.Events.Plans
public import Crypto.World.Close
import Crypto.Comp.Cases

/-! # The channel of the branches of a computation on qubits; computations that follow a plan -/

public section

/-! ## A state is determined by the values of all computations -/

namespace QL.Banks

open Crypto Crypto.Comp Crypto.Quantum Matrix

variable {n : ℕ} {D : QState n}

/-- The span of the observables of computations. -/
private def seen (n : ℕ) : Submodule ℂ (QState n) := .span ℂ {A | A.IsHermitian ∧ ∃ k : Comp world ℝ, k.obs n = A}

private theorem seen_conj {K A : QState n} (h : ∀ k : Comp world ℝ, ∃ k' : Comp world ℝ, k'.obs n = Kᴴ * k.obs n * K)
    (hA : A ∈ seen n) : Kᴴ * A * K ∈ seen n := by
  induction hA using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨herm, k, rfl⟩ := h'
    exact Submodule.subset_span ⟨isHermitian_conjTranspose_mul_mul K herm, h k⟩
  | zero => simp
  | add _ _ _ _ ih ih' => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem ih ih'
  | smul c _ _ ih => simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c ih

/-- `|a⟩⟨0| A |0⟩⟨b|` on the qubit `i`. -/
private def block (i : Fin n) (a b : BitVec 1) (A : QState n) : QState n := .of fun u v =>
  if pick (fun _ => i) u = a ∧ pick (fun _ => i) v = b then A (setBits (fun _ => i) 0#1 u) (setBits (fun _ => i) 0#1 v)
  else 0

/-- The operator `U` on the qubit `i`, and then zero is found there. -/
private theorem conj_eq_blocks (U : Matrix (BitVec 1) (BitVec 1) ℂ) (i : Fin n) (A : QState n) :
    (onQubits U fun _ => i)ᴴ * ((measP i false)ᴴ * A * measP i false) * onQubits U (fun _ => i) =
      ∑ a, ∑ b, (star (U 0#1 a) * U 0#1 b) • block i a b A := by
  have inj : Function.Injective fun _ : Fin 1 => i := fun _ _ _ => Subsingleton.elim ..
  have left (M : QState n) (u v) : ((onQubits U fun _ => i)ᴴ * M) u v =
      ∑ w, star (U w (pick (fun _ => i) u)) * M (setBits (fun _ => i) w u) v := by
    rw [onQubits_conjTranspose, onQubits_mul_apply inj]
    rfl
  have bit (w : BitVec 1) (u) : (setBits (fun _ => i) w u)[i.1] = w[0] := getElem_setBits_at inj w u 0 rfl
  ext u v
  rw [← conjTranspose_conjTranspose (_ * onQubits U _), conjTranspose_apply, conjTranspose_mul, left]
  simp only [Matrix.sum_apply, Matrix.smul_apply, block, of_apply, ite_and, smul_ite, smul_zero, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_const_zero, Finset.mem_univ, ite_true]
  simp [left, measP, bit, sum_bv1]
  ring

/-- The four blocks are combinations of what is found after the identity, NOT, `H` and `H S`. -/
private theorem seen_block {A : QState n} (hA : A ∈ seen n) (i : Fin n) (a b) : block i a b A ∈ seen n := by
  have wires (U : Matrix (BitVec 1) (BitVec 1) ℂ) : onWires U (fun _ => i.1) n = onQubits U fun _ => i :=
    onWires_eq U (fun _ => i.2) fun _ _ _ => Subsingleton.elim ..
  have gate (g : Crypto.Gate) (q) {M : QState n} := seen_conj (A := M) fun k => ⟨.ask (.gate g) q fun _ => k, rfl⟩
  have zero := seen_conj (K := measP i false)
    (fun k => ⟨.ask .measure i fun b => if b then .done 0 else k, by simp [obs]⟩) hA
  have flipped := gate .x (fun _ => i) zero
  have real := gate .h (fun _ => i) zero
  have imag := gate .s (fun _ => i) real
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc, ← onWires_mul] at imag
  have plain := conj_eq_blocks 1 i A
  rw [onQubits_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at plain
  rw [wires, conj_eq_blocks] at flipped real imag
  rw [plain] at zero
  have half : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by norm_cast; simp [← mul_inv]
  simp [sum_bv1, Gate.mat, classicalU, mul_apply, one_apply, ← mul_assoc, mul_right_comm _ Complex.I, half]
    at zero flipped real imag
  have ends (c : ℂ) := (seen n).smul_mem c (add_mem zero flipped)
  have turned := (seen n).smul_mem Complex.I imag
  obtain rfl | rfl := a.eq_zero_or_eq_one <;> obtain rfl | rfl := b.eq_zero_or_eq_one
  · exact zero
  · convert sub_mem (sub_mem real turned) (ends ((1 - Complex.I) / 2)) using 1
    match_scalars <;> norm_num [Complex.ext_iff]
  · convert sub_mem (add_mem real turned) (ends ((1 + Complex.I) / 2)) using 1
    match_scalars <;> norm_num [Complex.ext_iff]
  · exact flipped

/-- A Hermitian matrix on which every computation has the value zero is zero. The matrix units are reached qubit by
qubit: in the proof, `part m` is `|x⟩⟨y|` on the first `m` qubits and the identity on the others. -/
theorem eq_zero_of_valOn (herm : D.IsHermitian) (h : ∀ k : Comp world ℝ, valOn k ⟨n, D⟩ = 0) : D = 0 := by
  have dark {A} (hA : A ∈ seen n) : (A * D).trace = 0 := by
    induction hA using Submodule.span_induction with
    | mem _ h' =>
      obtain ⟨herm', k, rfl⟩ := h'
      refine Complex.ext (h k) (Complex.conj_eq_iff_im.1 ?_)
      rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, herm, herm', trace_mul_comm]
    | zero => simp
    | add _ _ _ _ ih ih' => simp [Matrix.add_mul, ih, ih']
    | smul _ _ _ ih => simp [ih]
  ext y x
  let part (m : ℕ) : QState n := .of fun u v =>
    if ∀ i : Fin n, if i < m then u[i] = x[i] ∧ v[i] = y[i] else u[i] = v[i] then 1 else 0
  have parts m (le : m ≤ n) : part m ∈ seen n := by
    induction m with
    | zero =>
      have one : part 0 = 1 := by
        ext u v
        simp [part, one_apply, BitVec.eq_of_getElem_eq_iff, Fin.forall_iff]
      exact one ▸ Submodule.subset_span ⟨isHermitian_one, .done 1, by simp [obs]⟩
    | succ m ih =>
      let q (_ : Fin 1) : Fin n := ⟨m, le⟩
      have bit (u : BitVec n) (i : Fin n) : (setBits q 0#1 u)[i] = if i = m then false else u[i] := by
        split
        · exact getElem_setBits_at (q := q) (fun _ _ _ => Subsingleton.elim ..) _ u 0 (Eq.symm ‹i.1 = m›)
        · exact getElem_setBits_off _ _ u i.2 fun _ e => ‹¬_› e.symm
      have first (u : BitVec n) : (pick q u)[0] = u[m] := getElem_pick q u 0
      have same (u v : BitVec n) : pick q u = pick q v ↔ u[m] = v[m] :=
        ⟨fun e => by rw [← first, e, first], fun e => BitVec.eq_of_getElem_eq fun i hi => by
          obtain rfl := Nat.lt_one_iff.1 hi
          rw [first, e, first]⟩
      convert seen_block (ih (by omega)) ⟨m, le⟩ (pick q x) (pick q y)
      ext u v
      simp only [part, block, of_apply, bit, same, q, ← ite_and]
      refine if_congr ⟨fun all => ⟨by simpa using all ⟨m, le⟩, fun i => ?_⟩, fun ⟨here, all⟩ i => ?_⟩ rfl rfl
      all_goals
        have := all i
        grind
  have whole : part n = single x y 1 := by
    ext u v
    simp +contextual [part, single_apply, BitVec.eq_of_getElem_eq_iff, Fin.forall_iff, forall_and, eq_comm]
  simpa [whole, trace_single_mul] using dark (parts n le_rfl)

end QL.Banks

/-! ## The branches of a computation on qubits, and the state after them -/

namespace QL

open Crypto Crypto.Comp Crypto.Quantum Matrix ITree
open scoped ComplexOrder

variable {Θ : QSig Empty Empty} {α β : Type} {n top : ℕ}

/-- `σ ↦ K σ Kᴴ` -/
@[expose] noncomputable def Banks.sandwich {m : ℕ} (K : Matrix (BitVec m) (BitVec n) ℂ) : QState n →ₗ[ℂ] QState m where
  toFun σ := K * σ * Kᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp] theorem Banks.sandwich_apply {m : ℕ} (K : Matrix (BitVec m) (BitVec n) ℂ) (σ) : sandwich K σ = K * σ * Kᴴ := rfl

open Banks

namespace QAct

/-- The acts along a path that starts on `top` qubits. -/
@[expose] def along : ℕ → Trace Θ → List QAct
  | _, [] => []
  | top, ⟨.gate g, q, _⟩ :: p => gate g q :: along top p
  | top, ⟨.measure, q, b⟩ :: p => read q b :: along top p
  | top, ⟨.alloc, k, _⟩ :: p => fresh top k :: along (top + (k : ℕ)) p
  | top, ⟨.free, k, _⟩ :: p => free k :: along (top - (k : ℕ)) p

/-- The bank after a list of acts. -/
noncomputable abbrev after (K : QBank) (l : List QAct) : QBank := l.foldl apply K

theorem apply_gate (K : QBank) (g qs) : apply K (gate g qs) = K.applyGate g qs := by
  rw [apply, QBank.applyGate]
  cases qubits id K.W K.W g.numQubits qs <;> rfl

/-- The number of qubits after an act. -/
@[expose, reducible] def width (W : ℕ) : QAct → ℕ
  | fresh _ k => W + k
  | free k => W - k
  | _ => W

/-- An act as a linear map. -/
@[expose] noncomputable def lin (W : ℕ) : (a : QAct) → QState W →ₗ[ℂ] QState (a.width W)
  | gate g qs => sandwich (onWires g.mat qs W)
  | read q b => if q < W then sandwich (measP q b) else .id
  | fresh _ k => sandwich (extendK W k)
  | free k => ∑ z, sandwich (traceK (W - k) W z)

theorem apply_eq (W : ℕ) (σ : QState W) (a : QAct) : apply ⟨W, σ⟩ a = ⟨a.width W, a.lin W σ⟩ := by
  cases a with
  | gate g qs =>
    by_cases h : ∀ j, qs j < W
    · exact (apply_gate ..).trans (QBank.applyGate_eq_conj h)
    · simp [apply, qubits, lin, width, onWires, h]
  | read q b => by_cases h : q < W <;> simp [apply, lin, width, h, measured_eq_conj]
  | fresh _ k => simp [apply, lin, width, QBank.extend, extend_eq_conj]
  | free k => simp [apply, lin, width, traceTo_eq_sum_conj]

end QAct

namespace Banks

open QAct

/-- The state of the lowest `n` qubits. -/
noncomputable abbrev stateAt (n : ℕ) (K : QBank) : QState n := K.qs.traceTo n

/-- The state after a list of acts is a linear function of the state before. -/
theorem exists_lin (n : ℕ) (l : List QAct) (W : ℕ) :
    ∃ f : QState W →ₗ[ℂ] QState n, ∀ σ, stateAt n (after ⟨W, σ⟩ l) = f σ := by
  induction l generalizing W with
  | nil => exact ⟨∑ z, sandwich (traceK n W z), fun σ => by simp [traceTo_eq_sum_conj]⟩
  | cons a l ih =>
    obtain ⟨f, hf⟩ := ih (a.width W)
    exact ⟨f ∘ₗ a.lin W, fun σ => by rw [after, List.foldl_cons, apply_eq]; exact hf _⟩

/-- The branches of `t`, on `top` qubits, whose result satisfies `P`. -/
@[expose] def branchesOf (top : ℕ) (t : Comp Θ α) (P : α → Prop) : Branches :=
  {l | ∃ p a, t.Path p a ∧ P a ∧ l = along top p}

open Classical in
/-- The branches as a list. -/
private noncomputable def branchList (P : α → Prop) : ℕ → Comp Θ α → List (List QAct)
  | _, .done a => if P a then [[]] else []
  | top, .ask (.gate g) q k => (branchList P top (k ())).map (gate g q :: ·)
  | top, .ask .measure q k => (branchList P top (k false)).map (read q false :: ·) ++
      (branchList P top (k true)).map (read q true :: ·)
  | top, .ask .alloc m k => (branchList P (top + (m : ℕ)) (k ())).map (fresh top m :: ·)
  | top, .ask .free m k => (branchList P (top - (m : ℕ)) (k ())).map (free m :: ·)
  | _, .ask .abort _ _ => []

private theorem nodup_branchList (P : α → Prop) (top) (t : Comp Θ α) : (branchList P top t).Nodup := by
  induction t generalizing top with
  | done a => rw [branchList]; split <;> simp
  | ask e q k ih =>
    cases e
    case measure =>
      exact .append ((ih ..).map List.cons_injective) ((ih ..).map List.cons_injective) (by simp [List.disjoint_left])
    case abort => exact List.nodup_nil
    case gate | alloc | free => exact (ih ..).map List.cons_injective
    all_goals exact Empty.elim ‹_›

private theorem mem_branchesOf_ask {P : α → Prop} {e q} {k : Θ.effects.Out e → Comp Θ α} {l} :
    l ∈ branchesOf top (.ask e q k) P ↔ ∃ r p a, (k r).Path p a ∧ P a ∧ l = along top (⟨e, q, r⟩ :: p) :=
  ⟨fun ⟨_, a, path, h, eq⟩ => have ⟨r, p, cons, path⟩ := path_ask.1 path; ⟨r, p, a, path, h, cons ▸ eq⟩,
    fun ⟨r, _, a, path, h, eq⟩ => ⟨_, a, .ask r path, h, eq⟩⟩

private theorem mem_branchList {P : α → Prop} {t : Comp Θ α} {l} : l ∈ branchList P top t ↔ l ∈ branchesOf top t P := by
  induction t generalizing top l with
  | done a => rw [branchList]; split <;> simp [branchesOf, along, *]
  | ask e q k ih =>
    have front {r top} (a : QAct) : l ∈ (branchList P top (k r)).map (a :: ·) ↔
        ∃ p b, (k r).Path p b ∧ P b ∧ l = a :: along top p := by
      simp only [List.mem_map, ih]
      exact ⟨fun ⟨_, ⟨p, b, path, h, eq⟩, cons⟩ => ⟨p, b, path, h, eq ▸ cons.symm⟩,
        fun ⟨p, b, path, h, eq⟩ => ⟨_, ⟨p, b, path, h, rfl⟩, eq.symm⟩⟩
    rw [mem_branchesOf_ask]
    cases e
    case abort => simp [branchList]
    case measure => rw [branchList, List.mem_append, front, front, Bool.exists_bool]; rfl
    case gate | alloc | free => rw [branchList, front]; exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
    all_goals exact Empty.elim ‹_›

private theorem channel_eq_sum (P : α → Prop) (t : Comp Θ α) (σ : QState n) :
    (branchesOf n t P).channel σ = ((branchList P n t).map fun l => stateAt n (after ⟨n, σ⟩ l)).sum := by
  classical
  rw [← List.sum_toFinset _ (nodup_branchList ..), ← finsum_mem_coe_finset, Branches.channel,
    show branchesOf n t P = (branchList P n t).toFinset from Set.ext fun _ => by simp [mem_branchList]]

theorem width_after {t : Comp Θ α} {p a} {K : QBank} (scope : ScopedFrom n K.W t) (path : t.Path p a) :
    (after K (along K.W p)).W = n := by
  induction path generalizing K with
  | done => exact scope
  | @ask e q k x p a _ ih =>
    have step (a) : (apply K a).W = a.width K.W := congrArg QBank.W (apply_eq K.W K.qs a)
    cases e
    case gate g _ => simpa [step, along] using ih (K := apply K (gate g q)) (step _ ▸ scope.2.2)
    case measure => simpa [step, along] using ih (K := apply K (read q x)) (step _ ▸ scope.2 x)
    case alloc => exact ih (K := K.extend q) scope
    case free => exact ih (K := K.free q) scope.2
    case abort => exact x.elim
    all_goals exact Empty.elim ‹_›

theorem on_branchesOf {t : Comp Θ α} (scope : t.Scoped n) (P : α → Prop) : (branchesOf n t P).On n :=
  ⟨(List.finite_toSet (branchList P n t)).subset fun _ => mem_branchList.2, by
    rintro _ ⟨p, a, path, -, rfl⟩ σ
    exact width_after (K := ⟨n, σ⟩) scope path⟩

open Classical in
/-- The value of what follows is taken in the state after the branches. -/
private theorem valOn_bind {F : Θ.QOracle} {t : Comp Θ α} (P : α → Prop) (k : Comp world ℝ) {K : QBank}
    (scope : ScopedFrom n K.W t) : valOn ((close F t).bind fun a => if P a then k else .done 0) K =
      valOn k ⟨n, ((branchList P K.W t).map fun l => stateAt n (after K l)).sum⟩ := by
  induction t generalizing K with
  | done a =>
    obtain ⟨W, σ⟩ := K
    obtain rfl : W = n := scope
    by_cases h : P a <;> simp [close, branchList, h, valOn, obs, traceTo_self]
  | ask e q c ih =>
    cases e <;> simp only [close, ask_bind, branchList, List.map_map, List.map_append, List.sum_append,
      Function.comp_def, after, List.foldl_cons]
    case gate g =>
      rw [valOn_gate _ _ scope.1, ih () (K := K.applyGate g q) (K.applyGate_W g q ▸ scope.2.2), apply_gate,
        K.applyGate_W]
    case measure =>
      rw [valOn_measure _ scope.1]
      simp only [QBank.measure, apply, dite_eq_left scope.1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ih _ (K := ⟨_, K.qs.measured ⟨q, scope.1⟩ _⟩) (scope.2 _)]
      simp [valOn, Matrix.mul_add]
    case alloc => rw [valOn_alloc, ih () (K := K.extend q) scope]; rfl
    case free => rw [valOn_free, ih () (K := K.free q) scope.2]; rfl
    case abort => simp [valOn, obs]
    all_goals exact Empty.elim ‹_›

theorem posSemidef_after {K : QBank} (h : K.qs.PosSemidef) (l : List QAct) :
    (stateAt n (after K l)).PosSemidef := by
  induction l generalizing K with
  | nil => simpa [traceTo_eq_sum_conj] using posSemidef_sum _ fun _ _ => h.mul_mul_conjTranspose_same _
  | cons a l ih =>
    refine ih (K := apply K a) ?_
    rw [apply_eq K.W K.qs]
    cases a
    case read q b => by_cases lt : q < K.W <;> simp [lin, lt, h, h.mul_mul_conjTranspose_same]
    case free => simpa [lin] using posSemidef_sum _ fun _ _ => h.mul_mul_conjTranspose_same _
    all_goals exact h.mul_mul_conjTranspose_same _

private theorem posSemidef_proj (ψ : Ket n) : (proj ψ).PosSemidef := posSemidef_vecMulVec_self_star ψ

/-- Linear maps that agree on pure states are equal. -/
private theorem ext_proj {M : Type} [AddCommGroup M] [Module ℂ M] {f g : QState n →ₗ[ℂ] M}
    (h : ∀ ψ, f (proj ψ) = g (proj ψ)) : f = g := by
  refine LinearMap.ext fun σ => ?_
  have polar (x y : BitVec n) : single x y (1 : ℂ) = (2⁻¹ : ℂ) • (proj (Pi.single x 1 + Pi.single y 1) +
      Complex.I • proj (Pi.single x 1 + Pi.single y Complex.I) -
        (1 + Complex.I) • (proj (Pi.single x 1) + proj (Pi.single y 1))) := by
    ext u v
    simp only [proj, single_apply, vecMulVec_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Pi.star_apply, Pi.add_apply, Pi.single_apply, eq_comm (a := x), eq_comm (a := y), ite_and]
    split_ifs <;> simp [Complex.ext_iff] <;> norm_num
  rw [matrix_eq_sum_single σ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_one (σ x y), ← smul_eq_mul, ← smul_single, polar]
  simp only [map_smul, map_sub, map_add, h]

open Classical in
/-- An instrument gives the channel of the branches. -/
theorem channel_branchesOf {ι : Type} [Fintype ι] {t : Comp Θ α} {F : Θ.QOracle}
    {K : ι → Matrix (BitVec n) (BitVec n) ℂ}
    {a : ι → α} (h : Acts n (close F t) K a) (scope : t.Scoped n) (P : α → Prop) (σ : QState n) :
    (branchesOf n t P).channel σ = ∑ i with P (a i), K i * σ * (K i)ᴴ := by
  choose f hf using fun l => exists_lin n l n
  have eval (σ) :
      ((branchList P n t).map f).sum σ = ((branchList P n t).map fun l => stateAt n (after ⟨n, σ⟩ l)).sum := by
    induction branchList P n t <;> simp [*]
  have same : ((branchList P n t).map f).sum = ∑ i with P (a i), sandwich (K i) := by
    refine ext_proj fun ψ => sub_eq_zero.1 (eq_zero_of_valOn (.sub ?_ ?_) fun k => ?_)
    · rw [eval]
      exact (List.sum_induction PosSemidef (fun _ _ => .add) .zero
        (List.forall_mem_map.2 fun l _ => posSemidef_after (posSemidef_proj ψ) l)).1
    · simpa using (posSemidef_sum _ fun i _ => (posSemidef_proj ψ).mul_mul_conjTranspose_same (K i)).1
    · have value := (valOn_bind (F := F) P k (K := ⟨n, proj ψ⟩) scope).symm
      rw [valOn_proj, h.val_bind, ← eval] at value
      simp only [valOn, Matrix.mul_sub, trace_sub, Complex.sub_re] at value ⊢
      rw [value, sub_eq_zero, LinearMap.sum_apply, Finset.sum_filter, Matrix.mul_sum, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split
      · rw [sandwich_apply, conj_proj, ← valOn_proj, valOn]
      · simp
  rw [channel_eq_sum, ← eval, same]
  simp

/-- The instrument of a computation that does not abort preserves the trace. -/
theorem trace_kraus {ι : Type} [Fintype ι] {t : Comp Θ α} {F : Θ.QOracle} {K : ι → Matrix (BitVec n) (BitVec n) ℂ}
    {a : ι → α} (h : Acts n (close F t) K a) (total : t.Total) (σ : QState n) :
    (∑ i, K i * σ * (K i)ᴴ).trace = σ.trace := by
  have pure {m} (ψ : Ket m) : (proj ψ).trace = nsq ψ := by
    simp [proj, trace, nsq, vecMulVec_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have same := ext_proj (f := traceLinearMap _ ℂ ℂ ∘ₗ ∑ i, sandwich (K i)) (g := traceLinearMap _ ℂ ℂ) fun ψ => by
    have := (val_one (total.close F) ψ).symm.trans (h.val_map _ ψ)
    simp [conj_proj, pure, this]
  simpa using congrArg (· σ) same

open scoped MatrixOrder Classical in
/-- A path with a result that the instrument does not have does not occur. -/
theorem null_of_acts {ι : Type} [Fintype ι] {t : Comp Θ α} {F : Θ.QOracle} {K : ι → Matrix (BitVec n) (BitVec n) ℂ}
    {a : ι → α} (h : Acts n (close F t) K a) (scope : t.Scoped n) {p b} (path : t.Path p b)
    (hb : ∀ i, a i = b → K i = 0) (σ : QState n) : (after ⟨n, σ⟩ (along n p)).qs = 0 := by
  suffices zero : stateAt n (after ⟨n, σ⟩ (along n p)) = 0 by
    have width := width_after (K := ⟨n, σ⟩) scope path
    generalize after _ _ = K at width zero ⊢
    obtain ⟨W, τ⟩ := K
    obtain rfl : W = n := width
    exact (traceTo_self τ).symm.trans zero
  obtain ⟨f, hf⟩ := exists_lin n (along n p) n
  rw [hf, ext_proj (f := f) (g := 0) fun ψ => ?_, LinearMap.zero_apply]
  have total := channel_branchesOf h scope (· = b) (proj ψ)
  rw [Finset.sum_eq_zero fun i hi => by simp [hb i (Finset.mem_filter.1 hi).2], channel_eq_sum] at total
  refine (hf _).symm.trans (List.all_zero_of_le_zero_le_of_sum_eq_zero ?_ total ?_)
  · exact List.forall_mem_map.2 fun l _ => (posSemidef_after (posSemidef_proj ψ) l).nonneg
  · exact List.mem_map.2 ⟨_, mem_branchList.2 ⟨p, b, path, rfl, rfl⟩, rfl⟩

/-! ### Measurements; computations without measurements -/

/-- Groups of qubits are measured; in a group that is marked, those that hold a one are reset. -/
@[expose] def Clears (p : Trace Θ) : Prop :=
  ∃ groups : List (List (ℕ × Bool) × Bool), p = groups.flatMap fun g => g.1.map (fun x => ⟨.measure, x.1, x.2⟩) ++
    (g.1.filter (g.2 && ·.2)).map fun x => ⟨.gate .x, fun _ => x.1, ()⟩

theorem Clears.along {p : Trace Θ} (h : Clears p) {top : ℕ} (base : ℕ) :
    QAct.Cleared base (along top (p.rename (base + ·))) := by
  have reads (l : List (ℕ × Bool)) (p : Trace Θ) : QAct.along top (l.map (fun x => ⟨.measure, base + x.1, x.2⟩) ++ p) =
      l.map (fun x => .read (base + x.1) x.2) ++ QAct.along top p := l.rec rfl fun _ _ => congrArg _
  have flips (l : List (ℕ × Bool)) (p : Trace Θ) :
      QAct.along top (l.map (fun x => ⟨.gate .x, fun _ => base + x.1, ()⟩) ++ p) =
        l.map (fun x => .gate .x fun _ => base + x.1) ++ QAct.along top p := l.rec rfl fun _ _ => congrArg _
  obtain ⟨groups, rfl⟩ := h
  refine ⟨groups, ?_⟩
  induction groups with
  | nil => rfl
  | cons g _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    simp only [QAct.group, List.filter_map, List.map_map, Function.comp_def, List.append_assoc, ← reads, ← flips,
      Trace.rename, List.map_append]
    rfl

theorem Clears.cleared {p : Trace Θ} (h : Clears p) (top : ℕ) : QAct.Cleared 0 (QAct.along top p) := by
  have same : p.rename (0 + ·) = p := by
    obtain ⟨groups, rfl⟩ := h
    simp [Trace.rename, renameQuery, List.map_flatMap, Function.comp_def]
  exact same ▸ h.along 0

/-- The qubit `q` is measured. -/
@[expose] def Reads (q : ℕ) (p : Trace Θ) : Prop := ∃ b, (⟨.measure, q, b⟩ : ITree.Event Θ.effects) ∈ p

theorem Reads.along {q} {p : Trace Θ} (h : Reads q p) (top : ℕ) : ∃ b, read q b ∈ QAct.along top p := by
  refine h.imp fun b mem => ?_
  clear h
  induction p generalizing top with
  | nil => cases mem
  | cons e p ih =>
    obtain rfl | later := List.mem_cons.1 mem
    · exact .head _
    obtain ⟨e, _, r⟩ := e
    cases e
    case gate | measure | alloc | free => exact .tail _ (ih _ later)
    case abort => exact r.elim
    all_goals exact Empty.elim ‹_›

/-- No qubit is measured. -/
inductive Planned : Comp Θ α → Prop
  | done (a) : Planned (.done a)
  | ask {e q k} : e ≠ .measure → (∀ r, Planned (k r)) → Planned (.ask e q k)

namespace Planned

variable {t : Comp Θ α}

/-- The branches follow one plan. -/
theorem branches (h : Planned t) (top : ℕ) : ∃ plan, branchesOf top t ⊤ ⊆ .planned plan := by
  induction h generalizing top with
  | done => exact ⟨[], by rintro _ ⟨_, _, ⟨⟩, -, rfl⟩; rfl⟩
  | @ask e q k unmeasured _ ih =>
    have front {r top'} (a : QAct) (only : ∀ r', r' = r) (act : ∀ p, along top (⟨e, q, r⟩ :: p) = a :: along top' p) :
        ∃ plan, branchesOf top (.ask e q k) ⊤ ⊆ .planned plan := by
      obtain ⟨plan, rest⟩ := ih r top'
      refine ⟨.inl a :: plan, ?_⟩
      rintro _ ⟨_, _, path, -, rfl⟩
      obtain ⟨r', p, rfl, next⟩ := path_ask.1 path
      obtain rfl := only r'
      exact ⟨_, rfl, _, rest ⟨p, _, next, trivial, rfl⟩, (act p).symm⟩
    cases e
    case gate | alloc | free => exact front (r := ()) _ (fun _ => rfl) fun _ => rfl
    case measure => exact (unmeasured rfl).elim
    case abort => exact ⟨[], fun _ ⟨_, _, path, _⟩ => (not_path_abort path).elim⟩
    all_goals exact Empty.elim ‹_›

theorem among (h : Planned t) {top a d : ℕ} :
    ∃ acts, (top, a, d, acts) ∈ Set.univ ∧ branchesOf top t ⊤ ⊆ .planned acts :=
  (h.branches top).imp fun _ follows => ⟨trivial, follows⟩

theorem bind {k : α → Comp Θ β} (h : Planned t) (hk : ∀ a, Planned (k a)) : Planned (t.bind k) := by
  induction h with
  | done => exact hk _
  | ask unmeasured _ ih => exact .ask unmeasured ih

theorem map (h : Planned t) (f : α → β) : Planned (t.map f) := bind_done_comp t f ▸ h.bind fun _ => .done _

theorem rename (h : Planned t) (ρ : ℕ → ℕ) : Planned (rename ρ t) := by
  induction h with
  | done => exact .done _
  | ask unmeasured _ ih => exact .ask unmeasured ih

theorem of_classical (h : t.Classical) : Planned t :=
  h.induction .done nofun (.ask nofun nofun)

theorem forM {f : Fin n → α → Comp Θ α} (h : ∀ i a, Planned (f i a)) (a : α) : Planned (forM f a) := by
  induction n generalizing a with
  | zero => exact .done _
  | succ n ih => exact forM_succ f a ▸ (h 0 a).bind (ih fun i => h i.succ)

theorem withQubits (h : Planned t) (k : ℕ) : Planned (withQubits k t) := by
  refine bind ?_ fun _ => h.bind fun _ => bind ?_ fun _ => .done _
  · unfold alloc; split
    exacts [.done _, .ask nofun .done]
  · unfold Comp.free; split
    exacts [.done _, .ask nofun .done]

end Planned

end Banks

end QL
