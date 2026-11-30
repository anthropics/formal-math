/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Appendix
public import QL.P03.PartOne.Ends.Basic
import QL.Quantum.Built.Universal.Composition.Unit
import QL.Quantum.Texts.Calls.HRun
import QL.Close.Format.Printed
import QL.Quantum.Texts.Close.Bounds
import QL.P03.PartOne.Written

/-! # Paper 3: Fact A.3 and the size of the distinguisher of Corollary 5.2 on the trusted machine -/

public section

namespace QL.P03

open QL.Common Matrix Real Ket Crypto
open scoped NNReal

/-! ## Fact A.3 -/

section
variable {a o : ℕ} (β : HBox a o)

/-- The fixed qubit. -/
private def firstOut {W : Type} (s : (Fin o → Bool) × W) : Bool := (List.ofFn s.1).headD false

/-- `a₀` is the probability of the answer `1`. -/
private theorem amp_eq (plain : β.Plain) :
    AE.amp (β.V fun _ => false) (fun _ => false, β.zero) firstOut = (hbit β []).real true := by
  have one : Quantum.nsq (β.V (fun _ => false) *ᵥ ket (fun _ => false, β.zero)) = 1 := by
    rw [Quantum.nsq_mulVec_of_isometry _ (β.unitary _), nsq_ket]
  rw [hbit, HBox.law, show β.adv = ket β.zero from plain, tensorOfTwo_single, ← PMF.pr_singleton, PMF.pr_map,
    PMF.pr_map, show padTo a [] = fun _ => false from rfl, pr_born one]
  rfl

variable [P02.Turns]

/-- The law of the outcome, with phase shifts within `2^(-q)`. -/
private noncomputable def outcome (q l : ℕ) : PMF (ZMod (2 ^ l)) :=
  AE.law (P02.fourierOp q 1 l).op (β.V fun _ => false) (fun _ => false, β.zero) firstOut

private theorem hasLaw_estimator (plain : β.Plain) (q l : ℕ) :
    (estimator q l ((Plug.single β).socket a o)).HasLaw (W := β.W) β.adv (outcome β q l) := by
  have call : (((Plug.single β).socket a o).call fun _ => false).mat = Hole.atReg 0 (β.V fun _ => false) := by
    simp only [Socket.mat_call, Plug.socket, Staged.mat_named, Staged.mat_step, Plug.widen_self]
  have law := AE.hasLaw_circuit (W := β.W) (s₀ := fun _ => false) (zero := β.zero)
    (good := fun y => (List.ofFn y).headD false) (l := l) call (β.unitary _) β.nsq_adv
    (P02.mat_fourierBy q) (P02.good_fourierOp q).op
  convert law
  · unfold estimator
    congr!
  · simp only [outcome, AE.law, show β.adv = ket β.zero from plain, tensorOfTwo_single]
    rfl

/-- The exact transforms are replaced by those that are made of gates. -/
private theorem le_pr_outcome (k l : ℕ) : 8 / π ^ 2 - 2⁻¹ ^ (k + 1) ≤ (outcome β (k + l + 6) l).prob
    (AE.Close (AE.amp (β.V fun _ => false) (fun _ => false, β.zero) firstOut)) := by
  have ideal := AE.le_pr_close (N := P02.Further) (l := l) (z := (fun _ => false, β.zero)) (good := firstOut)
    (β.unitary fun _ => false)
  have run := AE.tv_runs_le (z := (fun _ => false, β.zero)) (good := firstOut) (β.unitary fun _ => false)
    (P02.good_fourierOp (k := 1) (l := l) (k + l + 6)) 1
  have near := (PMF.tv_map_le _ _ (· 0)).trans run
  rw [PMF.map_pi_apply, PMF.map_pi_apply, P02.ideal_fourierOp, Nat.cast_one, one_mul, one_mul] at near
  have small : 2 * (l.choose 2 * 2⁻¹ ^ (k + l + 6) : ℝ) ≤ 2⁻¹ ^ (k + 1) := by
    have le_pow : (l.choose 2 : ℝ) ≤ 16 * 2 ^ l := mod_cast (Nat.choose_le_two_pow l 2).trans (by omega)
    calc _ ≤ 2 * (16 * 2 ^ l * 2⁻¹ ^ (k + l + 6) : ℝ) := by gcongr
      _ = _ := by
        simp only [inv_pow]
        field
  exact sub_le_iff_le_add.2 (ideal.trans ((PMF.pr_le_add_tv ..).trans
    (add_le_add_right ((PMF.tv_comm ..).trans_le (near.trans small)) _)))

end

variable {G : Type} [Gates G]

variable (G) in
/-- The inputs `l`, `k`, `𝒜`. -/
private structure AEIn : Type where
  (l k : ℕ)
  A : Common.QuantumCircuit G
  test : IsTest A 0

private abbrev AEIn.data (z : AEIn G) : List Unit × List Unit := (unary z.l, unary z.k)

private theorem exists_estimating [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built] [Fact HMode.allow] :
    ∃ t : ∀ z : AEIn G, Alg holeSig (Option (ZMod (2 ^ z.l))),
    HFast (told 0 AEIn.data) (·.A.inputQubits) (·.A.outputQubits) (fun z => 2 ^ z.l) (fun z => 2 * 2 ^ z.l - 1) t ∧
      ∀ z, Follows z.A.inputQubits z.A.outputQubits (estimating (z.k + z.l + 6) z.l) (t z) ∧
        ∀ β : HBox z.A.inputQubits z.A.outputQubits, β.Plain → Among.ok β.env →
          (t z).Dist (holeLaws β) ((outcome β (z.k + z.l + 6) z.l).map some) := by
  classical
  let Γ := told 0 (AEIn.data (G := G))
  have given : Poly Γ fun z => (UnaryNumber.mk 0, unary z.l, unary z.k) := .given
  have hl : PolyU Γ fun z => z.l := given.snd.fst.un_length.congr fun _ => by simp
  have ha : PolyU Γ fun z => z.A.inputQubits := (Poly.un_const 0).congr fun z => congrArg UnaryNumber.mk z.test.ins.symm
  have ho : PolyU Γ fun z => z.A.outputQubits :=
    (Poly.un_const 1).congr fun z => congrArg UnaryNumber.mk z.test.out.symm
  have hΓ : (QCtx.of Γ).Ok := .of Poly.given.un_leafCount .sz
  have zeros {n : Γ.ι → ℕ} (hn : PolyU Γ n) : Poly Γ fun z (_ : Fin (n z)) => false := .lam (.fin hn) (.const false)
  obtain ⟨_, _, _⟩ := P02.Turns.Built.circuits
  have circuit := AE.calls_circuit (Q := .of Γ) (g := fun _ y => (List.ofFn y).headD false)
    (HStg.once hΓ ha ho (zeros ha) ⟨rfl, Nat.zero_le _⟩) (fun _ => le_rfl) (.pi (.fin ho) .bool) (.const _) hl
    (zeros ho) (by poly) (P02.reg_further hΓ) P02.poly_further_zero
    (P02.stg_fourier (e := fun z => z.k + z.l + 6) hΓ (by poly) (.un_const 1) hl)
  obtain ⟨t, fast, H, -⟩ := HCalls.once (Q := .of Γ) (Y := fun z => ZMod (2 ^ z.l)) (r := fun _ => 1)
    (R := fun z => estimator (z.k + z.l + 6) z.l) (circuit.congr fun _ _ => by unfold estimator; congr!)
      (dec := fun _ => dec)
    (PolyDec.zmod ((Poly.const 2).nat_pow hl)) fun _ => Dec.dec_enc
  refine ⟨_, (fast.map (f := fun _ => some) Poly.var.some).mono (.const 2) (fun z => ?_) fun _ => (mul_one _).le,
    fun z => ⟨?_, fun β plain env => ?_⟩⟩
  · have pos : 1 ≤ 2 ^ z.l := Nat.one_le_two_pow
    dsimp only
    omega
  · exact (H z).2.1.within fun serves => serves.bind fun _ _ => .pure _
  · exact ((H z).2.2 β _ (hasLaw_estimator β plain _ _) env).map some

variable [Gates.Matrices G] [Gates.Lawful G]

/-- The claim on the law of the outcome. -/
private def AEIn.Good (z : AEIn G) (μ : PMF (Option (ZMod (2 ^ z.l)))) : Prop :=
  8 / π ^ 2 - 2⁻¹ ^ z.k ≤ μ.prob {o | ∃ y ∈ o, y ∈ AE.Close (z.A.prob (fun _ => false) fun _ => true)}

/-- It holds with room for errors in the gates. -/
private theorem AEIn.good [P02.Turns] (z : AEIn G) (E : HEnv) {μ}
    (near : μ.totalVariation ((outcome (z.A.box z.test.wf z.A.blank E) (z.k + z.l + 6) z.l).map some) ≤
      2⁻¹ ^ (z.k + 1)) :
    z.Good μ := by
  let β := z.A.box z.test.wf z.A.blank E
  let a₀ := z.A.prob (fun _ => false) fun _ => true
  have gates := (PMF.abs_pr_sub_le_tv μ _ (some '' AE.Close a₀)).trans near
  have fourier := le_pr_outcome β z.k z.l
  have amp : AE.amp (β.V fun _ => false) (fun _ => false, β.zero) firstOut = a₀ :=
    (amp_eq β (Common.QuantumCircuit.plain_box _ E)).trans (z.test.tests (fun _ : Unit => []) ())
  rw [amp] at fourier
  rw [PMF.pr_map, Set.preimage_image_eq _ (Option.some_injective _)] at gates
  have same : some '' AE.Close (l := z.l) a₀ = {o | ∃ y ∈ o, y ∈ AE.Close a₀} := by
    ext o
    simp [and_comm, eq_comm]
  calc _ = 8 / π ^ 2 - 2⁻¹ ^ (z.k + 1) - (2⁻¹ : ℝ) ^ (z.k + 1) := by ring
    _ ≤ μ.prob (some '' AE.Close a₀) := by linarith [(abs_le.1 gates).1]
    _ = _ := congrArg _ same

variable [Enc G]

variable (G) in
/-- No assumption. P03 Fact A.3 on the trusted machine. -/
theorem exists_amplitudeEstimation [Gates.Turned G] :
    ∃ᵈ (s : Made) (e : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (s' : Expand.Linear) (C : ℕ),
      AmplitudeEstimation G s.oalg (Expand.unroller e w s.oalg r) (Expand.machine e w s.oalg s') C := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have given : Poly (told 0 AEIn.data) fun z : AEIn G => (UnaryNumber.mk 0, unary z.l, unary z.k) := .given
  obtain ⟨t, fast, spec⟩ := @exists_estimating G _ _ _ _ τ (built_of_worded worded) ⟨trivial⟩
  obtain ⟨s, e, w, r, s', C, Z, width, closed⟩ := exists_linear fast (·.test.wf) (fun _ => Nat.one_le_two_pow) (by poly)
  refine ⟨s, e, w, r, s', C, e, Z, width, τ, fun l k A hA => ?_⟩
  let z : AEIn G := ⟨l, k, A, hA⟩
  obtain ⟨⟨μ, law, coherent, written, machine⟩, follows⟩ := closed z
  obtain rfl := law.unique ((spec z).2 _ (Common.QuantumCircuit.plain_box _ _) rfl)
  have long : k < leafCount (unary k) := (length_unary k).ge.trans_lt (length_lt_leafCount _)
  have short : k ≤ bitSize (unary l, unary k) := le_trans (by size) (leafCount_le_length_bitsOf _)
  have errors : (2⁻¹ : ℝ) ^ (bitSize (unary l, unary k) + 7) ≤ 2⁻¹ ^ (k + 1) := half_pow_le (by omega)
  exact ⟨_, z.good _ ((PMF.tv_self _).le.trans (by positivity)), coherent, written,
    machine.mono le_rfl fun _ near => z.good _ (near.trans errors), follows _ (spec z).1⟩

/-! ## The size of the distinguisher of Corollary 5.2 -/

/-- The last qubits, on which no gate acts, and the measurements are removed. -/
private theorem exists_cut {G : Type} [Gates G] {D : Common.QuantumCircuit G} (wf : D.WellFormed) {w : ℕ}
    (inside : ∀ g ∈ D.gates, ∀ j, (g.qubit j : ℕ) < D.inputQubits + D.outputQubits + w) :
    ∃ steps, Common.QuantumCircuit.WellFormed ⟨D.inputQubits, D.outputQubits, w, steps⟩ ∧
      steps.length = D.gates.length ∧
      (Common.QuantumCircuit.gates ⟨D.inputQubits, D.outputQubits, w, steps⟩).map (listed Fin.val) =
        D.gates.map (listed Fin.val) := by
  let cut (g : Placed (D.inputQubits + D.outputQubits + D.otherQubits) G)
      (hg : ∀ j, (g.qubit j : ℕ) < D.inputQubits + D.outputQubits + w) :
        Placed (D.inputQubits + D.outputQubits + w) G :=
    ⟨g.gate, fun j => ⟨g.qubit j, hg j⟩, fun _ _ e => g.distinct (Fin.ext (Fin.mk.inj e))⟩
  refine ⟨(D.gates.pmap cut inside).map .inl, .of_gates fun g hg => ?_, by simp, ?_⟩
  · obtain ⟨g, mem, rfl⟩ := List.mem_pmap.1 hg
    rintro _ ⟨j, hj, rfl⟩
    exact wf.input g (Common.QuantumCircuit.mem_gates.1 mem) _ ⟨j, hj, rfl⟩
  · have gates : Common.QuantumCircuit.gates ⟨D.inputQubits, D.outputQubits, w, (D.gates.pmap cut inside).map .inl⟩ =
        D.gates.pmap cut inside :=
      List.filterMap_map.trans List.filterMap_some
    rw [gates, List.map_pmap]
    exact List.pmap_eq_map (f := listed Fin.val) inside

private theorem length_flatMap_le {α β : Type} {l : List α} {f : α → List β} {p : α → Bool} {n : ℕ}
    (h : ∀ s ∈ l, (f s).length ≤ 1 + bif p s then n else 0) : (l.flatMap f).length ≤ l.length + l.countP p * n := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have first := h s (.head _)
    have rest := ih fun s hs => h s (.tail _ hs)
    rw [List.flatMap_cons, List.length_append, List.length_cons, List.countP_cons, add_mul]
    cases hp : p s <;> simp [hp, -List.length_flatMap] at first ⊢ <;> omega

omit [Gates.Lawful G] in
/-- A unit with at most one call and one register, without tests and exchanges, adds its own size to that of `V`. -/
private theorem exists_copied_add [Letters G] [Gates.Equipped G] [mode : HMode] [Phase] [Hosts G] (plain : ¬mode.allow)
    {a' : ℕ} {T : HUnit a' 1} {V : Common.QuantumCircuit G} (hV : V.WellFormed) (wf : T.WF V.inputQubits V.outputQubits)
    (calls : T.calls ≤ 1) (one : T.r ≤ 1) :
    ∃ D Z, IsTest D a' ∧ Copied (T.template G) V D Z ∧ D.size ≤ V.size + (T.template G).size := by
  obtain ⟨Z, copied⟩ := exists_copiedAt (G := G) T.expand
  obtain ⟨above, apart, listing, cells⟩ := copied V (fun _ _ => .of_foreign (Gates.Equipped.own _)) wf.expand
  have noTest : (T.template G).Plain := HJob.WF.plain_written wf.expand.job plain
  have inside : ∀ x ∈ (T.circuit V).gates.map (listed Fin.val), ∀ q ∈ x.2,
      q < a' + 1 + (T.expand.w + V.otherQubits) := by
    have visible (i : Fin (a' + 1 + T.expand.w)) : (i : ℕ) < a' + 1 + (T.expand.w + V.otherQubits) := by omega
    refine listing ▸ List.forall_mem_flatMap.2 fun s hs => ?_
    cases s with
    | gate g => exact List.forall_mem_singleton.2 (List.forall_mem_ofFn_iff.2 fun j => visible _)
    | call b ins outs k =>
      have first : (k : ℕ) = 0 := Nat.lt_one_iff.1 (k.2.trans_le (HUnit.r_expand.trans_le one))
      obtain ⟨hins : ins.length = V.inputQubits, houts : outs.length = V.outputQubits, -⟩ := wf.template _ hs
      have copy (q : Fin (V.inputQubits + V.outputQubits + V.otherQubits)) : ((ins ++ outs).map (·.1)).getD q
          (a' + 1 + (T.expand.w + (q - (V.inputQubits + V.outputQubits) + (V.otherQubits + (V.otherQubits + 1)) * k))) <
            a' + 1 + (T.expand.w + V.otherQubits) := by
        by_cases port : q < ((ins ++ outs).map (·.1)).length
        · rw [List.getD_eq_getElem _ _ port, List.getElem_map]
          exact visible _
        · rw [List.getD_eq_default _ _ (not_lt.1 port), first]
          rw [List.length_map, List.length_append] at port
          omega
      cases b <;> simpa [listed] using fun g _ j => copy _
    | zero | swap => exact (noTest _ hs).elim
  have count : (T.circuit V).gates.length ≤ (T.template G).steps.length + V.gates.length := by
    have once : (T.template G).calls ≤ 1 := HUnit.calls_template.trans_le calls
    rw [← List.length_map (listed Fin.val)]
    refine (congrArg _ listing).trans_le ((length_flatMap_le fun s hs => ?_).trans
      (Nat.add_le_add_left ((Nat.mul_le_mul_right _ once).trans_eq (one_mul _)) _))
    cases s with
    | gate => rfl
    | call b => cases b <;> simp
    | zero | swap => exact (noTest _ hs).elim
  obtain ⟨steps, cut, length, same⟩ := exists_cut (wf.circuit hV) (w := T.expand.w + V.otherQubits) fun g hg j =>
    inside _ (List.mem_map_of_mem hg) _ (List.mem_ofFn.2 ⟨j, rfl⟩)
  refine ⟨_, _, ⟨cut, rfl, rfl⟩, ⟨_, _, inverseGates Gates.Equipped.own, above, apart, same.trans listing, cells⟩, ?_⟩
  have gates : V.gates.length ≤ V.steps.length := List.length_filterMap_le ..
  have wires : (T.template G).qubits = a' + 1 + T.expand.w := rfl
  change a' + 1 + (T.expand.w + V.otherQubits) + steps.length ≤ _
  rw [Common.QuantumCircuit.size, Template.size, length]
  omega

variable (G) in
/-- No assumption. P03 Corollary 5.2, last sentence of the proof. -/
theorem exists_feedingSize [Gates.Kitted G] : ∃ᵈ (s : Made) (C : ℕ), FeedingSize G s.oalg C := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.plain.gates G
  let _ := Phase.none
  have given : Poly (told 0 FixedData.data) fun x => (UnaryNumber.mk 0, x.A, x.q, x.g, x.α2, x.δ) := .given
  have hn := Poly.un_dim (given.snd.fst.app (Poly.fin_mk (h := fun x : FixedData => x.params.m1) (.const 0)))
  have hm : PolyU (told 0 FixedData.data) FixedData.m := by poly
  have hp : PolyU (told 0 FixedData.data) fun x => fixP x.m x.q x.g x.α2 x.δ :=
    polyU_fixP hm (by poly) (by poly) (by poly) (by poly) fun x => ⟨x.params.m1, x.params.g1, x.params.α0, x.params.δ0⟩
  have hj : PolyU (told 0 FixedData.data) fun x => fixJ x.n x.q x.δ := by poly
  have hB : Poly (told 0 FixedData.data) fun x => qBasis x.q x.A :=
    poly_qBasis hn (by poly) (by poly) fun x => one_le_two.trans x.params.q2
  obtain ⟨T, unit, cost⟩ := exists_feeding hm hn (by poly) (by poly) hp hj hB.matrix_intCast (by poly)
    fun x => x.params.reduced x.A
  obtain ⟨s, maps⟩ := (unit.poly.hunit_template (G := G)).exists_returns
  obtain ⟨C, le⟩ := (((PBd.const 6).mul cost).of_le fun _ => HUnit.size_template_le (G := G)).exists_le_pow
    fun x => (Nat.add_le_add x.params.m1 x.params.n1).trans (by dsimp only; omega)
  refine ⟨s, C, fun m n q g A α2 δ m1 n1 q2 g1 α0 δ0 δ1 => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero g := ⟨by omega⟩
  let x : FixedData := ⟨m, n, q, g, A, α2, δ, m1, n1, q2, g1, α0, δ0, δ1⟩
  refine ⟨_, maps x, ?_⟩
  rintro ⟨a, o, w, l⟩ ⟨wf, rfl : a = _, rfl : o = _⟩
  obtain ⟨D, Z, test, copied, small⟩ := exists_copied_add id wf (unit.wf x) (unit.calls x) (unit.register x)
  exact ⟨(unit.wf x).template, (unit.builds x).template (E := Letters.env G) wf (unit.wf x), D, Z, test, copied,
    small.trans (Nat.add_le_add_left (le x) _)⟩

end QL.P03
