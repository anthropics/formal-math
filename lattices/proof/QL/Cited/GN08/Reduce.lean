/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.GN08.Local
import QL.Algo.Lattice.Routines

/-! # Algorithm 1 of [GN08] returns a slide-reduced basis (Lemma 1) -/

public section

namespace QL.Slide

open Matrix Module Submodule RatLat Alg

variable {n k c : ℕ} {G B B₁ B' : Matrix (Fin n) (Fin n) ℤ}

local notation "𝐐" => ratM G

theorem mem_starts : c ∈ starts k n ↔ c < n ∧ k ∣ c := by simp [starts]

theorem mem_starts_tail : c ∈ (starts k n).tail ↔ c < n ∧ k ∣ c ∧ 0 < c := by
  obtain _ | n := n
  · simp [starts]
  · rw [starts, List.range_succ_eq_map, List.filter_cons_of_pos (by simp), List.tail_cons]
    obtain _ | c := c <;> simp

theorem lt_of_starts_tail {u v : List ℕ} (split : (starts k n).tail = u ++ c :: v) : ∀ c' ∈ u, c' + k ≤ c := by
  intro c' hc'
  have sorted : ((starts k n).tail).Pairwise (· < ·) := (List.pairwise_lt_range.filter _).tail
  have lt := (List.pairwise_append.1 (split ▸ sorted)).2.2 c' hc' c (.head _)
  have dvd {x} (hx : x ∈ u ++ c :: v) : k ∣ x := (mem_starts_tail.1 (split ▸ hx)).2.1
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd (x := c) (by simp)) (dvd (x := c') (by simp [hc'])))
  omega

/-- The bound for the squared Gram-Schmidt norms of LLL-reduced bases; it depends on the input only. -/
@[expose] def gsBound (G : Matrix (Fin n) (Fin n) ℤ) : ℚ := 2 ^ n * G.det

variable (k G B) in
/-- The inner loop does not modify such a basis. -/
structure Settled : Prop where
  unit : IsUnit B.det
  lll : IsLLL (rowsGram 𝐐 B)
  primal : IsPrimal k (rowsGram 𝐐 B)

open Classical in
variable (k G B) in
/-- A bound for the rounds that remain: the potential can fall so often, and while it stands, two rounds settle the
basis. -/
@[expose] noncomputable def roundsLeft : ℕ := 3 * falls (potential k (rowsGram 𝐐 B)) +
  if Settled k G B then 0 else if IsPrimal k (rowsGram 𝐐 B) then 1 else 2

variable (hG : (ratM G).PosDef)
include hG

theorem tame_of_isLLL (hB : IsUnit B.det) (h : IsLLL (rowsGram 𝐐 B)) : Tame 𝐐 B (gsBound G) := by
  have pos := posDef_rowsGram hG hB.ne_zero
  have low (i) : gsSq (rowsGram 𝐐 B) i ≤ gsBound G := gsSq_le_of_isLLL hG hB h i
  refine ⟨hB, each_iff.2 fun i hi => ?_, List.forall_mem_ofFn_iff.2 fun i => ?_⟩
  · have lt : i < n := by simpa using hi
    rw [bot_sup_eq, List.getElem_ofFn, listSpan_take]
    exact (gs_eq_distSq hG hB.ne_zero ⟨i, lt⟩).ge.trans ((dite_eq_left lt).trans_le (low _))
  · calc quadZ 𝐐 (B i) = rowsGram 𝐐 B i i := (rowsGram_apply_self ..).symm
      _ ≤ n * gsBound G := h.size.diag_le_mul pos low i
      _ ≤ (n + 1) * gsBound G := by linarith [(gsSq_pos pos i).le.trans (low i)]

/-! ## The inner loop -/

/-- Line 5: the new basis, and its GSO. -/
theorem sure_lll_line {S : Interface} {ans : AllowedAnswers S} (hB : IsUnit B.det) :
    Sure ans (LLL.run (ratM (B * G * Bᵀ))) fun r =>
      ({ r with b := r.b * B } : LLL.Data n ℚ) = gso 𝐐 (lllBasis (B * G * Bᵀ) * B) := fun r o => by
  have pos := rowsGram_intCast (K := ℚ) G B ▸ posDef_rowsGram hG hB.ne_zero
  have valid := (LLL.sure_run pos r o).1.valid pos
  have basis : r.b = lllBasis (B * G * Bᵀ) := (out_lllTextInt pos).1 (out_bind.2 ⟨r, o, out_pure.2 rfl⟩)
  exact basis ▸ gso_of_valid (rowsGram_intCast (K := ℚ) G B ▸ valid)

/-- Line 5. -/
theorem lll_line (hk : 0 < k) (hB : IsUnit B.det) (e : B₁ = lllBasis (B * G * Bᵀ) * B) :
    IsUnit B₁.det ∧ IsLLL (rowsGram 𝐐 B₁) ∧ potential k (rowsGram 𝐐 B₁) ≤ potential k (rowsGram 𝐐 B) ∧
      (IsLLL (rowsGram 𝐐 B) → B₁ = B) ∧ (IsPrimal k (rowsGram 𝐐 B) → IsPrimal k (rowsGram 𝐐 B₁) ∨
        4 * potential k (rowsGram 𝐐 B₁) ≤ 3 * potential k (rowsGram 𝐐 B)) := by
  have before : ratM (B * G * Bᵀ) = rowsGram 𝐐 B := (rowsGram_intCast G B).symm
  have pos : (ratM (B * G * Bᵀ)).PosDef := before ▸ posDef_rowsGram hG hB.ne_zero
  have after : rowsGram (ratM (B * G * Bᵀ)) (lllBasis (B * G * Bᵀ)) = rowsGram 𝐐 B₁ := by
    rw [before, e, rowsGram_mul]
  obtain ⟨unit, lll⟩ := lllBasis_spec pos
  have unit₁ : IsUnit B₁.det := e ▸ det_mul _ B ▸ unit.mul hB
  refine ⟨unit₁, after ▸ lll, potential_le (posDef_rowsGram hG unit₁.ne_zero) fun c hc _ => ?_, fun h => ?_,
    fun h => ?_⟩
  · exact after ▸ before ▸ vol_lllBasis_le pos hc.le
  · rw [e, lllBasis_eq_one pos (before.symm.subst h), Matrix.one_mul]
  · exact after ▸ before ▸ IsPrimal.lllBasis pos hk (before ▸ h)

variable (k G B₁) in
/-- The state of lines 6 to 9 after the blocks that begin in `u`. -/
structure Primed (u : List ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Prop where
  tame : Tame 𝐐 B (gsBound G)
  same : ∀ c, k ∣ c → flag B.row c = flag B₁.row c
  sharp : ∀ j < n, j / k * k ∈ u → Sharp (rowsGram 𝐐 B) j (blockEnd k n j)
  fixed : IsPrimal k (rowsGram 𝐐 B₁) → B = B₁

omit hG in
theorem Tame.primed (h : Tame 𝐐 B₁ (gsBound G)) : Primed k G B₁ [] B₁ := ⟨h, fun _ _ => rfl, nofun, fun _ => rfl⟩

theorem Keeps.primed {u s} (kept : Keeps 𝐐 (Primed k G B₁ u) s) (hk : 0 < k) (hc : c ∈ starts k n) :
    Abides Shortest (Admissible (min k n)) (hkzReduce 𝐐 c (min (c + k) n) s)
      (Keeps 𝐐 (Primed k G B₁ (u ++ [c]))) := by
  obtain ⟨B, rfl, h⟩ := kept
  obtain ⟨lt, dvd⟩ := mem_starts.1 hc
  have apart {c'} (dvd' : k ∣ c') : c' ≤ c ∨ c + k ≤ c' := (le_or_gt c' c).imp_right fun lt => by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dvd' dvd)
    omega
  refine (abides_hkzReduce hG (one_le_detSq hG) h.tame (by omega) (min_le_right ..) (by omega)).imp fun _ new =>
    new.imp fun B' h' => ⟨h'.tame, fun c' dvd' => (h'.same c' (by have := apart dvd'; omega)).trans (h.same c' dvd'),
      fun j hj mem => ?_, fun primal => (h'.fixed fun j le lt => ?_).trans (h.fixed primal)⟩
  · have start := Nat.div_mul_le_self j k
    have next : j < j / k * k + k := add_one_mul (j / k) k ▸ mul_comm k _ ▸ Nat.lt_mul_div_succ j hk
    by_cases here : j / k * k = c
    · exact blockEnd_eq (j := j) dvd (by omega) (by omega) ▸ h'.sharp j (by omega) (by omega)
    · refine (h.sharp j hj (by simpa [here] using mem)).congr hG h.tame.unit.ne_zero h'.tame.unit.ne_zero
        (lt_blockEnd hk hj) blockEnd_le fun i hi => h'.same i ?_
      have := apart (dvd_mul_left k (j / k))
      have := apart (dvd_mul_left k (j / k + 1))
      simp only [blockEnd, add_one_mul, List.mem_cons, List.not_mem_nil, or_false] at *
      omega
  · exact blockEnd_eq (n := n) dvd le (by omega) ▸ h.fixed primal ▸ primal j (by omega)

theorem abides_primalPass (hk : 0 < k) (h : Tame 𝐐 B₁ (gsBound G)) : Abides Shortest (Admissible (min k n))
    (forEach (starts k n) (gso 𝐐 B₁) fun c => hkzReduce 𝐐 c (min (c + k) n))
    (Keeps 𝐐 (Primed k G B₁ (starts k n))) :=
  .forEach (fun u => Keeps 𝐐 (Primed k G B₁ u)) ⟨_, rfl, h.primed⟩ fun _ _ _ _ split h' =>
    h'.primed hG hk (by simp [split])

private theorem falls_le_of_le (hB' : IsUnit B'.det) (le : potential k (rowsGram 𝐐 B') ≤ potential k (rowsGram 𝐐 B)) :
    falls (potential k (rowsGram 𝐐 B')) ≤ falls (potential k (rowsGram 𝐐 B)) :=
  falls_mono (potential_pos (posDef_rowsGram hG hB'.ne_zero)) le

/-- A fall of the potential outweighs everything else. -/
private theorem roundsLeft_lt (hB' : IsUnit B'.det)
    (drop : 4 * potential k (rowsGram 𝐐 B') ≤ 3 * potential k (rowsGram 𝐐 B)) :
    roundsLeft k G B' < roundsLeft k G B := by
  have := falls_lt (one_le_potential hG hB'.ne_zero) drop
  unfold roundsLeft
  split_ifs <;> omega

variable (k G B) in
/-- `B'` comes from `B` by rounds that modify the basis, or by none. -/
structure Later (B' : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unit : IsUnit B'.det
  potential_le : potential k (rowsGram 𝐐 B') ≤ potential k (rowsGram 𝐐 B)
  progress : B' = B ∨ roundsLeft k G B' < roundsLeft k G B

omit hG in
theorem Later.trans (h : Later k G B B₁) (h' : Later k G B₁ B') : Later k G B B' :=
  ⟨h'.unit, h'.potential_le.trans h.potential_le, h'.progress.elim (· ▸ h.progress) fun lt =>
    .inr (h.progress.elim (· ▸ lt) lt.trans)⟩

theorem abides_primalRound (hk : 0 < k) (hB : IsUnit B.det) :
    Abides Shortest (Admissible (min k n)) (primalRound k G B) (Sum.elim
      (fun B' => Tame 𝐐 B' (gsBound G) ∧ Later k G B B' ∧ B' ≠ B) fun s => s = gso 𝐐 B ∧ Settled k G B) := by
  obtain ⟨unit, lll, below, fixed, keeps⟩ := lll_line hG hk hB rfl
  refine .step_bind (.step_bind (.bind ⟨sure_lll_line hG hB, .none⟩ fun r line => .step_bind ?_))
  refine line ▸ (abides_primalPass hG hk (tame_of_isLLL hG unit lll)).bind ?_
  rintro _ ⟨B₂, rfl, h⟩
  refine .pure ?_
  rw [gso_b]
  generalize lllBasis (B * G * Bᵀ) * B = B₁ at *
  have primal : IsPrimal k (rowsGram 𝐐 B₂) := fun j hj =>
    h.sharp j hj (mem_starts.2 ⟨(Nat.div_mul_le_self j k).trans_lt hj, dvd_mul_left ..⟩)
  have same : potential k (rowsGram 𝐐 B₂) = potential k (rowsGram 𝐐 B₁) := Finset.prod_congr rfl fun c hc => by
    simp at hc
    exact vol_congr hG unit.ne_zero h.tame.unit.ne_zero hc.1.le (h.same c hc.2)
  have settles (before : IsPrimal k (rowsGram 𝐐 B)) : Settled k G B₂ ∨ roundsLeft k G B₂ < roundsLeft k G B :=
    (keeps before).imp (fun kept => h.fixed kept ▸ ⟨unit, lll, kept⟩) fun drop =>
      roundsLeft_lt hG h.tame.unit (same ▸ drop)
  split_ifs with e
  · exact ⟨e ▸ rfl, e ▸ (settles (e ▸ primal)).resolve_right (e ▸ lt_irrefl _)⟩
  refine ⟨h.tame, ⟨h.tame.unit, same ▸ below, .inr ?_⟩, e⟩
  have unsettled : ¬Settled k G B := fun done => e (fixed done.lll ▸ h.fixed ((fixed done.lll).symm ▸ done.primal))
  have := falls_le_of_le hG h.tame.unit (same ▸ below)
  by_cases before : IsPrimal k (rowsGram 𝐐 B)
  · refine (settles before).elim (fun done => ?_) id
    simp only [roundsLeft, done, unsettled, before, ite_true, ite_false]
    omega
  · simp only [roundsLeft, unsettled, before, primal, ite_true, ite_false]
    split_ifs <;> omega

theorem abides_primalLoop (hk : 0 < k) (hB : IsUnit B.det) : Abides Shortest (Admissible (min k n))
    (.loop (primalRound k G) B) (Keeps 𝐐 fun B₁ => Settled k G B₁ ∧ Later k G B B₁) := by
  refine .loop (Later k G B) ⟨hB, le_rfl, .inl rfl⟩ fun B' h => (abides_primalRound hG hk h.unit).imp ?_
  rintro (_ | _) ⟨first, second⟩
  exacts [h.trans second.1, ⟨B', first, second, h⟩]

/-! ## The dual blocks -/

variable (k G B₁) in
/-- A bound for the answers of the oracle in the dual blocks. -/
@[expose] noncomputable def dualBound : ℕ :=
  ((starts k n).tail.map fun c => coeffBound (dualForm (rowsGram 𝐐 B₁) k (c + 1 - k))).sum

variable (k G B₁) in
/-- The state of lines 11 to 14 after the blocks that end in `u`. -/
structure Dualized (u : List ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unit : IsUnit B.det
  flags : ∀ i, (∀ c ∈ u, c < i) → flag B.row i = flag B₁.row i
  rows : ∀ i : Fin n, (∀ c ∈ u, c < i) → B i = B₁ i
  outcome : B = B₁ ∧ (∀ c ∈ u, DualSharp k (rowsGram 𝐐 B₁) c) ∨
    4 * potential k (rowsGram 𝐐 B) ≤ 3 * potential k (rowsGram 𝐐 B₁)
  entry_le : ∀ K, (∀ i j, (B₁ i j).natAbs ≤ K) → ∀ i j,
    (B i j).natAbs ≤ (n * (2 * dualBound k G B₁ + 2) ^ (mergeOrder k).length + 1) ^ u.length * K

omit hG in
theorem dualized_start (h : IsUnit B₁.det) : Dualized k G B₁ [] B₁ :=
  ⟨h, fun _ _ => rfl, fun _ _ => rfl, .inl ⟨rfl, nofun⟩, by simp⟩

theorem Dualized.next {u v} (h : Dualized k G B₁ u B) (hk : 0 < k) (hB₁ : IsUnit B₁.det)
    (split : (starts k n).tail = u ++ c :: v) : Abides Shortest (Admissible (min k n))
    (dsvpReduce (gso 𝐐 B₁) k (c + 1 - k) B) (Dualized k G B₁ (u ++ [c])) := by
  have mem : c ∈ (starts k n).tail := by simp [split]
  obtain ⟨lt, dvd, pos⟩ := mem_starts_tail.1 mem
  have le := Nat.le_of_dvd pos dvd
  have fits : k + (c + 1 - k) ≤ n := by omega
  have after {i} (hi : c + 1 - k ≤ i) : ∀ c' ∈ u, c' < i := fun c' hc' => by
    have := lt_of_starts_tail split c' hc'
    omega
  have lemma3 : block (rowsGram 𝐐 B) (c + 1 - k) k = block (rowsGram 𝐐 B₁) (c + 1 - k) k := by
    rw [block_eq_gramQ hG h.unit.ne_zero fits, block_eq_gramQ hG hB₁.ne_zero fits, h.flags _ (after le_rfl)]
    exact congrArg _ (congrArg _ (funext fun i => congrArg _ (h.rows _ (after (by simp)))))
  rw [min_eq_left (le.trans lt.le)]
  refine (abides_dsvpReduce hG h.unit hB₁ hk le lt lemma3 (A := dualBound k G B₁) fun α short i =>
    (short.natAbs_le (posDef_dualForm (posDef_rowsGram hG hB₁.ne_zero)) i).trans
      (List.single_le_sum (by simp) _ (List.mem_map_of_mem mem))).imp ?_
  rintro B' (⟨rfl, sharp⟩ | ⟨⟨U, unit, rfl, small⟩, drop⟩)
  · refine ⟨h.unit, fun i hi => h.flags i fun c' hc' => hi c' (by simp [hc']),
      fun i hi => h.rows i fun c' hc' => hi c' (by simp [hc']),
      h.outcome.imp_left (And.imp_right fun old => List.forall_mem_append.2 ⟨old, by simpa using sharp⟩),
      fun K hK i j => (h.entry_le K hK i j).trans ?_⟩
    exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) (by simp))
  have unit' : IsUnit (emb n (c + 1 - k) U).det := (det_emb fits).symm ▸ unit
  have new : IsUnit (emb n (c + 1 - k) U * B).det := det_mul _ B ▸ unit'.mul h.unit
  have flags (i) (hi : i ≤ n) (out : i ≤ c + 1 - k ∨ c < i) : flag (emb n (c + 1 - k) U * B).row i = flag B.row i :=
    flagAt_mul hG unit' h.unit hi fun l l' lt le => (emb_apply (by omega)).trans (ite_eq_right (by omega))
  have fall : 4 * potential k (rowsGram 𝐐 (emb n (c + 1 - k) U * B)) ≤ 3 * potential k (rowsGram 𝐐 B) := by
    refine potential_drop (posDef_rowsGram hG new.ne_zero) (fun c' lt' dvd' => ?_) lt dvd drop
    rcases eq_or_ne c' c with rfl | ne
    · linarith [vol_pos (posDef_rowsGram hG new.ne_zero) c']
    · refine (vol_congr hG h.unit.ne_zero new.ne_zero lt'.le
        (flags c' lt'.le ((lt_or_gt_of_ne ne).imp_left fun lt => ?_))).le
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dvd dvd')
      omega
  refine ⟨new, fun i hi => ?_, fun i hi => ?_, .inr ?_, fun K hK i j => ?_⟩
  · have lt := hi c (by simp)
    rcases le_total i n with hn | hn
    · exact (flags i hn (.inr lt)).trans (h.flags i (after (by omega)))
    · rw [flag_of_le _ hn, flag_of_le _ hn, ← flag_of_le _ le_rfl, ← flag_of_le _ le_rfl, flag_row_eq_top_iff.2 new,
        flag_row_eq_top_iff.2 hB₁]
  · have lt := hi c (by simp)
    refine .trans (funext fun j => ?_) (h.rows i (after (by omega)))
    simp [mul_apply, emb_apply (.inl (.inr (show k + (c + 1 - k) ≤ i by omega)))]
  · have := potential_pos (k := k) (posDef_rowsGram hG new.ne_zero)
    rcases h.outcome with ⟨rfl, -⟩ | old <;> linarith
  · rw [mul_apply, List.length_append, List.length_singleton, pow_succ', mul_assoc]
    refine (Int.natAbs_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (Int.natAbs_mul ..).trans_le
      (Nat.mul_le_mul (natAbs_emb_le fits (Nat.one_le_pow _ _ (by omega)) small i l) (h.entry_le K hK l j))).trans ?_)
    rw [Finset.card_fin, smul_eq_mul, ← mul_assoc]
    gcongr
    omega

theorem abides_dualPass (hk : 0 < k) (hB₁ : IsUnit B₁.det) : Abides Shortest (Admissible (min k n))
    (forEach (starts k n).tail B₁ fun c => dsvpReduce (gso 𝐐 B₁) k (c + 1 - k))
    (Dualized k G B₁ (starts k n).tail) :=
  .forEach (Dualized k G B₁) (dualized_start hB₁) fun _ _ _ _ split h => h.next hG hk hB₁ split

/-! ## The outer loop -/

theorem abides_slideRound (hk : 0 < k) (hB : IsUnit B.det) :
    Abides Shortest (Admissible (min k n)) (slideRound k G B) (Sum.elim
      (fun B' => IsUnit B'.det ∧ roundsLeft k G B' < roundsLeft k G B)
      fun B' => IsUnit B'.det ∧ IsLLL (rowsGram 𝐐 B') ∧ IsSlideReduced k (rowsGram 𝐐 B')) := by
  refine .step_bind ((abides_primalLoop hG hk hB).bind ?_)
  rintro _ ⟨B₁, rfl, done, later⟩
  refine (abides_dualPass hG hk done.unit).bind fun B₂ h => .pure ?_
  have progress : B₂ = B₁ ∧ _ ∨ roundsLeft k G B₂ < roundsLeft k G B :=
    h.outcome.imp_right fun drop => roundsLeft_lt hG h.unit (by linarith [later.potential_le])
  split_ifs with e
  · obtain ⟨rfl, dual⟩ := progress.resolve_right (e ▸ lt_irrefl _)
    exact e ▸ ⟨done.unit, done.lll, done.lll.size,
      done.primal, fun c lt dvd pos => dual c (mem_starts_tail.2 ⟨lt, dvd, pos⟩)⟩
  · exact ⟨h.unit, progress.elim (fun ⟨e', _⟩ => e' ▸ later.progress.resolve_left (e' ▸ e)) id⟩

/-- [GN08, Lemma 1], the output: a slide-reduced basis; the queries are forms of rank at most `k`. That the text
terminates follows from `feas_slideReduce`. -/
theorem abides_slideReduce (hk : 0 < k) : Abides Shortest (Admissible (min k n)) (slideReduce k G) fun B =>
    IsUnit B.det ∧ IsLLL (rowsGram 𝐐 B) ∧ IsSlideReduced k (rowsGram 𝐐 B) :=
  .step_bind <| .loop (fun B => IsUnit B.det) (by simp) fun _ h =>
    (abides_slideRound hG hk h).imp (by rintro (_ | _) p; exacts [p.1, p])

end QL.Slide
