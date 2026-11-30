/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Decoding.Means
import QL.Quantum.Stages.Rules.Forms
import QL.Run.Party.Texts.Tape
import QL.Quantum.Texts.Calls.HRun
public import QL.Quantum.Built.Estimate.Staged
public import QL.P02.QFinite.Sample
import QL.Quantum.Built.Simon.Hides
import QL.Run.Party.Texts.Unfold
public import QLStatement.P03.Text.One.Shot
public import QL.Close.Words.Asked

/-! # Paper 3, Fact A.3 and Proposition 11.4: estimation by coherent calls -/

public section

namespace QL.P03

open Crypto Matrix Ket Alg
open scoped Kronecker ENNReal NNReal

variable {n p len : ℕ}

/-- The box as a distinguisher with `p` bits of precision. -/
@[expose]
noncomputable def boxLaw (p : ℕ) (β : HBox (n * p) 1) (y : Grid p n) : PMF Bool := (β.law (vecBits p y)).map (· 0)

/-- The constant `C` of Theorem A. -/
@[expose] def cA : ℕ := 10 ^ 16

/-- The errors with which the circuits of an algorithm or of a subroutine may be carried out, in all. -/
@[expose] noncomputable def tolerance : ℝ≥0 := 1 / 100

theorem add_tolerance_le {x : ℝ≥0∞} {p : ℝ} (h : x ≤ .ofReal (1 - p - 0.01)) (hp : p ≤ 0.99) :
    x + tolerance ≤ .ofReal (1 - p) := by
  grw [h, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by norm_num [tolerance])

instance {a : ℕ} : DecidableEq (Own len a) := inferInstance

variable (β : HBox (n * p) 1) (F : (Fin len → Bool) → Shot (Grid p n)) (ε ε' : ℚ)

/-- The grid point is added to its register. -/
@[expose] def writePoint (u : Own len (n * p)) : Own len (n * p) := ((u.1.1, addPoint (F u.1.1.toBools).1 u.1.2), u.2)

/-- The operator of the circuit `𝒜`. -/
@[expose] noncomputable def shotOp : Matrix (Vis len (n * p) 1 × β.W) (Vis len (n * p) 1 × β.W) ℂ :=
  funMatrix (setFlag F) ⊗ₖ 1 * Hole.ctl (fun u : Own len (n * p) => β.dir false u.1.2) *
    ((funMatrix (writePoint F) * (F2.walsh len ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1

/-- The content of the flag qubit. -/
@[expose] def flag {a : ℕ} {W : Type} (x : Vis len a 1 × W) : Bool := x.1.1.2

/-- The outcome of one run of the circuit of Fact A.3; the other qubits of `𝒟` start in the state `β.adv`. -/
@[expose] noncomputable def runLaw [P02.Turns] : PMF (ZMod (2 ^ lgT ε)) :=
  (born (AE.op (P02.fourierOp (phaseBits ε ε') 1 (lgT ε)).op (shotOp β F) (visZero .., β.zero) flag *ᵥ
    tensorOfTwo (ket (0, 0)) (tensorOfTwo (ket (visZero ..)) β.adv))).map fun x => x.1.1 0

/-- The law of the estimate of `E Z` from coherent calls. -/
@[expose] noncomputable def qmean [P02.Turns] : PMF ℚ :=
  (PMF.pi fun _ : Fin (reps ε') => runLaw β F ε ε').map readMean

variable {β F ε ε'}

private theorem involutive_writePoint : (writePoint F).Involutive := fun u => by
  ext <;> simp [writePoint, addPoint]

private theorem involutive_setFlag : (setFlag (o := 1) F).Involutive := fun x => by simp [setFlag]

theorem isUnitary_shotOp : IsUnitary (shotOp β F) :=
  have point : IsUnitary (funMatrix (writePoint F)) := funMatrix_isometry involutive_writePoint.injective
  have flag : IsUnitary (funMatrix (setFlag (o := 1) F)) := funMatrix_isometry involutive_setFlag.injective
  have coins := (IsUnitary.kronecker Sieve.isUnitary_walsh .one).kronecker .one
  ((flag.kronecker .one).mul ((isUnitary_ctl fun _ => β.isUnitary_dir ..).submatrix _)).mul
    (((point.mul coins).kronecker .one).kronecker .one)

variable (F) in
/-- The basis state with `ω`, its grid point, the sign for the answer, and the qubits of `𝒟`. -/
private def filled {W : Type} (x : Bits len × (Fin 1 → Bool) × W) : Vis len (n * p) 1 × W :=
  ((((x.1, vecBits p (F x.1.toBools).1), (F x.1.toBools).sign (x.2.1 0)), x.2.1), x.2.2)

private theorem filled_injective {W : Type} : (filled F (W := W)).Injective := fun x y e => by
  simp only [filled, Prod.mk.injEq] at e
  exact Prod.ext e.1.1.1.1 (Prod.ext e.1.2 e.2)

private theorem shotOp_mulVec : shotOp β F *ᵥ ket (visZero .., β.zero) = funMatrix (filled F) *ᵥ fun x =>
    ((√2 : ℂ)⁻¹) ^ len * (β.V (vecBits p (F x.1.toBools).1) *ᵥ tensorOfTwo (ket fun _ => false) (ket β.zero))
    x.2 := by
  funext ⟨⟨⟨⟨u, g⟩, f⟩, y⟩, w⟩
  have zero (g : Grid p n) : addPoint g (fun _ => false) = vecBits p g := funext fun _ => by simp [addPoint]
  simp only [tensorOfTwo_single, mulVec_single_one]
  simp [shotOp, Hole.ctl, Ket.ctl, mul_apply, Fintype.sum_prod_type, one_apply, visZero, F2.walsh, HBox.dir,
    funMatrix_apply, setFlag, writePoint, zero, filled, mulVec, dotProduct, ite_and]
  split
  · simp [Finset.mul_sum, mul_comm, *]
  · rfl

/-- A measurement of the flag qubit gives `1` with probability `a₀ = (1 + E Z) / 2`. -/
theorem amp_shotOp (h : β.Plain) :
    2 * AE.amp (shotOp β F) (visZero .., β.zero) flag - 1 = signMean (valueLaw (boxLaw p β) F) := by
  have unit (x) : Quantum.nsq (β.V x *ᵥ tensorOfTwo (ket fun _ => false) (ket β.zero)) = 1 := by
    rw [Quantum.nsq_mulVec_of_isometry _ (β.unitary x)]
    simp
  have hadamard : ‖((√2 : ℂ)⁻¹) ^ len‖ ^ 2 = (2 ^ len : ℝ)⁻¹ := by simp [pow_right_comm _ len]
  rw [signMean, valueLaw, ← PMF.pr_singleton, PMF.pr_bind, PMF.expectation, tsum_fintype,
    ← (Bits.equivBools len).sum_comp, AE.amp, shotOp_mulVec, weight_funMatrix filled_injective]
  congr 2
  simp only [boxLaw, HBox.law, show β.adv = ket β.zero from h, PMF.pr_map, pr_born (unit _), Ket.weight,
    Finset.sum_filter, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [norm_mul, mul_pow, hadamard]
  simp [flag, filled, Bits.equivBools, PMF.real]
  congr

theorem qmean_eq [P02.Turns] (h : β.Plain) :
    qmean β F ε ε' = meanLaw (shotOp β F) (visZero .., β.zero) flag ε ε' := by
  simp only [qmean, meanLaw, runLaw, outcomeLaw, AE.law, show β.adv = ket β.zero from h, tensorOfTwo_single]

theorem meanOk_readMean {r : ℕ} (y : Fin r → ZMod (2 ^ lgT ε)) : MeanOk ε ε' (readMean y) := by
  obtain ⟨h, m, e⟩ := readMean_spec y
  refine ⟨h, le_max_of_le_right (Nat.le_of_dvd (Nat.two_pow_pos _) ?_)⟩
  have dvd := Rat.den_dvd m (2 ^ (lgT ε + 4))
  rw [Rat.divInt_eq_div] at dvd
  rw [e]
  exact_mod_cast dvd

section
variable [P02.Turns]

/-- The answers to the calls for means. -/
@[expose] noncomputable def meanLawQ (p : ℕ) (β : HBox (n * p) 1) (q : (meanSig n).Query) : PMF ℚ :=
  qmean β (q.1.finite p).run q.2.1 q.2.2

/-- P03 Proposition 11.4, the step «Quantum estimation». -/
theorem meanLawQ_mem (h : β.Plain) (q) : meanLawQ p β q ∈ (meanTask p (boxLaw p β)).laws q := by
  refine fun v => ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((PMF.mem_support_iff ..).2 hy)
    exact meanOk_readMean x
  · simpa only [meanTask, meanLawQ, qmean_eq h, not_le, ← amp_shotOp h, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      using pr_meanLaw isUnitary_shotOp _ _ v

theorem prob_one_le (h : β.Plain) {α : Type} (t : Alg (meanSig n) α) (P) :
    t.prob (.one (meanLawQ p β)) P ≤ t.prob (meanTask p (boxLaw p β)).laws P :=
  prob_mono_laws fun q _ e => e ▸ meanLawQ_mem h q

end

private theorem getD_ofFn {a : ℕ} (y : Fin a → Bool) : (fun k : Fin a => (List.ofFn y).getD k false) = y := by simp

private theorem mat_shotCircuit (β : HBox (n * p) 1) (F : (Fin len → Bool) → Shot (Grid p n)) (R) :
    (shotCircuit F R ((Plug.single β).socket (n * p) 1)).mat = Hole.atReg 0 (shotOp β F) := by
  let e (X : Type) : X × (Fin 1 → β.W) ≃ X × β.W := (Equiv.refl X).prodCongr (.funUnique ..)
  have idle {X : Type} (U : Matrix X X ℂ) : U ⊗ₖ (1 : Matrix (Fin 1 → β.W) (Fin 1 → β.W) ℂ) =
      (U ⊗ₖ (1 : Matrix β.W β.W ℂ)).submatrix (e X) (e X) := by
    ext; simp [e, one_apply, funext_iff, Fin.forall_fin_one]
  have call : (Hole.ctl fun u : Own len (n * p) => Hole.atReg (0 : Fin 1) (β.V u.1.2)) =
      (Hole.ctl fun u : Own len (n * p) => β.dir false u.1.2).submatrix (e _) (e _) := by
    ext; simp [Hole.ctl, Ket.ctl, Hole.atReg, e, Fin.eq_zero, HBox.dir]
  have point : ((Ket.ctl fun ω => funMatrix (addPoint (F (Bits.toBools ω)).1)) * F2.walsh len ⊗ₖ 1) ⊗ₖ
      (1 : Matrix Bool Bool ℂ) = funMatrix (writePoint F) * (F2.walsh len ⊗ₖ 1) ⊗ₖ 1 := by
    rw [← Matrix.mul_one (1 : Matrix Bool Bool ℂ), mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
    simp [Ket.ctl, funMatrix_apply, writePoint, one_apply, ite_and]
    split_ifs <;> simp_all
  change Staged.mat (A := _ × (Fin 1 → β.W)) (B := _ × (Fin 1 → β.W)) _ = _
  simp only [shotCircuit, Staged.holdsBits, Staged.mat_tidy, ↓Staged.mat_seq_holds, Staged.mat_seq, Staged.mat_beside,
    Staged.mat_guided, Staged.mat_onFst, Staged.mat_onSnd, Staged.mat_given, Staged.mat_writes,
    Staged.mat_step, Socket.mat_call, Plug.socket, Staged.mat_named, Plug.widen_self, getD_ofFn, Ket.ctl_const_swap,
    ← F2.walsh_eq_prod, point]
  rw [call, idle, idle, submatrix_mul_equiv, submatrix_mul_equiv, Hole.atReg_zero, shotOp]

theorem hasLaw_aeRun [P02.Turns] (β : HBox (n * p) 1) (q : (aeSig n).Query) :
    (aeRun p ((Plug.single β).socket (n * p) 1) q).HasLaw (W := β.W) β.adv
      (runLaw β (q.1.finite p).run q.2.1 q.2.2) := by
  have law R := AE.hasLaw_circuit (W := β.W) (s₀ := visZero ..) (zero := β.zero) (good := (·.1.2)) (l := lgT q.2.1)
    (mat_shotCircuit β (q.1.finite p).run R) isUnitary_shotOp β.nsq_adv
    (P02.mat_fourierBy (phaseBits q.2.1 q.2.2)) (P02.good_fourierOp _).op
  convert law _
  · unfold aeRun shotRun
    congr!
  · rfl

/-- The records and the value of the text of Lemma A.2 come from one run. -/
private theorem poly_records {Γ : Ctx} {n p : Γ.ι → ℕ} {e : ∀ i, Est (n i)}
    {ω : ∀ i, Fin ((e i).finite (p i)).len → Bool} (he : Poly Γ e) (hp : PolyU Γ p) (hω : Poly Γ ω) :
    Poly Γ fun i => (((((e i).finiteText (S := Cryptography.silent) (p i) (ω i)).unfold ⊤).upTo []).1,
      ((e i).finite (p i)).run (ω i)) :=
  have text : Brisk Γ (fun _ => ⊤) _ := Est.brisk_finiteText (S := fun _ => Cryptography.silent) he hp hω
  have fin i := text.events_ne_top i
  have certain i := (unfolds_unfold (fun q : Empty => q.elim) (fin i)).certain
  have value i := (always_unfold (fin i) (((e i).always_finiteText (p i) (ω i)).sure _)).value
  (EffI.poly_records (text.unfold (ex := fun _ => true) fun _ (q : Empty) => q.elim) certain).congr
    fun i => congrArg _ (value i)

/-- At least half of the bound for the calls is used, and there are no more tests than the bound. -/
@[expose] def halfUsed : Tally where
  carrier := {p | p.1 ≤ 2 * p.2.1 false ∧ p.2.2.1 ≤ p.1}
  zero_mem' := ⟨le_rfl, le_rfl⟩
  add_mem' h h' := ⟨(add_le_add h.1 h'.1).trans_eq (mul_add ..).symm, add_le_add h.2 h'.2⟩

section
variable [HMode] [Phase] [Among] {Q : QCtx} {n p len l m : Q.par.ι → ℕ} (hQ : Q.Ok) (hn : PolyU Q.par n)
  (hp : PolyU Q.par p) (hlen : PolyU Q.par len)
include hQ hn hp hlen

/-- The circuit `𝒜` has one copy of `𝒟°` and no test. -/
private theorem stg_shotCircuit {F : ∀ j, (Fin (len (Q.π j)) → Bool) → Shot (Grid (p (Q.π j)) (n (Q.π j)))}
    {R : ∀ _, _ → List BinaryTree}
    (hF : Poly (Q.on fun j => Fin (len (Q.π j)) → Bool) fun x => (R x.1 x.2.1, F x.1 x.2.1))
    (signs : Poly (Q.on fun j => Fin (len (Q.π j)) → Bool) fun x => (F x.1 x.2.1).2) :
    HStg Q True (fun i => n i * p i) (fun _ => 1) (fun _ => 4) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤)
      (fun 𝓑 j => shotCircuit (F j) (R j) (𝓑.socket (n (Q.π j) * p (Q.π j)) 1)) (.exact 0) := by
  have size := hn.un_mul hp
  have coins : Q.Reg fun j => Bits (len (Q.π j)) := .bits (PolyU.bd (hQ.poly hlen))
  have point : Q.Reg fun j => Fin (n (Q.π j) * p (Q.π j)) → Bool := .pi (.fin (hQ.poly size)) .bool
  have own : Q.Reg fun j => Own (len (Q.π j)) (n (Q.π j) * p (Q.π j)) := (coins.prod point).prod .bool
  have out : Q.Reg fun _ => Fin 1 → Bool := .pi .const .bool
  have bools : Poly (Q.on fun j => Bits (len (Q.π j))) fun x => x.2.1.toBools :=
    Poly.var.fun_map (φ := fun _ y => decide (y = 1)) (Poly.var.eq (.const _)).decide
  have both := hF.feed (f := fun j ω => (R j ω, F j ω)) Ctx.Le.refl.ext bools fun _ => trivial
  let Q' := (Q.ext (fun j => Bits (len (Q.π j))) ⊤).ext
    (fun x => List BinaryTree × Shot (Grid (p (Q.π x.1)) (n (Q.π x.1))))
    fun x v => v = (R x.1 x.2.1.toBools, F x.1 x.2.1.toBools)
  have hQ' : Q'.Ok := (hQ.ext coins).ext both.small
  have add : Poly (Q'.on fun x => Fin (n (Q.π x.1.1) * p (Q.π x.1.1)) → Bool) fun x => addPoint x.1.2.1.2.1 x.2.1 := by
    have bits : Poly Q'.all _ := poly_vecBits (hQ'.poly hn) (hQ'.poly hp) Poly.var.snd.fst
    have width : PolyU Q'.all _ := hQ'.poly size
    poly [addPoint]
  have set : Poly (Q.on fun j => Vis (len (Q.π j)) (n (Q.π j) * p (Q.π j)) 1) fun x => setFlag (F x.1) x.2.1 := by
    have onBits := signs.feed (f := fun j ω => (F j ω).2) Ctx.Le.refl.ext bools fun _ => trivial
    have onVisible := onBits.feed (f := fun j u => (F j (Bits.toBools u)).2)
      (Ctx.Le.refl.ext (α := fun j => Vis (len (Q.π j)) (n (Q.π j) * p (Q.π j)) 1) (P := fun _ _ => True))
      Poly.var.fst.fst.fst fun _ => trivial
    simp only [setFlag, List.ofFn_succ, List.headD_cons]
    poly [Shot.sign]
  have walsh := QStg.unitary (rev := True) (QOp.walsh hQ hlen) fun _ => mul_eq_one_comm.1 Sieve.isUnitary_walsh
  have twice {n p} (g : Grid p n) y : addPoint g (addPoint g y) = y := funext fun _ => by simp [addPoint]
  have added : QStg Q' True ⊤ ⊤ fun x => .map (addPoint x.2.1.2.1) :=
    .involution hQ' point.weaken.weaken add fun _ => twice _
  have written : QStg (Q.ext (fun j => Bits (len (Q.π j))) ⊤) True ⊤ ⊤
      fun x => .given (R x.1 x.2.1.toBools, F x.1 x.2.1.toBools) fun v => .writes (addPoint v.2.1) id :=
    .given (hQ.ext coins) (.of_small point.weaken) (.of_small point.weaken) both (added.writes [] fun _ _ _ => rfl)
  have first := (walsh.before_all point).seq (QStg.onSnd_all (E := fun j ω => .given (R j ω.toBools, F j ω.toBools)
    fun v => .writes (addPoint v.2.1) id) hQ coins written).tidy
  have flag := (QStg.involution (rev := True) hQ (own.prod out) set fun _ => involutive_setFlag).writesCopy
    (v := fun _ x => x.1.2) Poly.var.fst.snd
  have held := HStg.answered (rev := True) (tight := .exact 0) (o := fun _ => 1) false nofun (hQ.ext own) size
    (.const _) Poly.var.fst.snd ⟨rfl, Nat.zero_le _⟩
  have call := HStg.guided (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) (rev := True) (N := fun _ => 1) (c := fun _ => 1)
    (r := fun _ => 1) (C := fun 𝓑 j u => ((𝓑.socket _ 1).call u.1.2).seq (.holdsBits (·.1))) hQ (.of_small own)
    held
  refine (((HStg.small ((first.before_all .bool).before_all out) (.const _) _).seq
    ((call.codes (fun _ _ _ => ?_) fun _ _ _ => ?_).seq (.small flag.tidy (.const _) _))).congr fun 𝓑 j => ?_)
  · simp [Codes.when]
  · simp [Codes.when]
  · simp only [shotCircuit, getD_ofFn, ← F2.walsh_eq_prod]

variable [Fact HMode.allow] [P02.Turns] [P02.Turns.Built]

/-- (Time), (Oblivious circuits), for one run: the template is constructed from the parameters, reads all other data
from its input register, and has at least `T` and fewer than `2 T` copies of `𝒟°` and of its inverse, and fewer than
`2 T` tests. -/
private theorem calls_shotRun (hl : PolyU Q.par l) (hm : PolyU Q.par m) {len' l' m' : Q.all.ι → ℕ}
    (e : len' = fun j => len (Q.π j)) (e' : l' = fun j => l (Q.π j)) (e'' : m' = fun j => m (Q.π j))
    {F : ∀ j, (Fin (len' j) → Bool) → Shot (Grid (p (Q.π j)) (n (Q.π j)))}
    {R : ∀ _, _ → List BinaryTree}
    (hF : Poly (Q.on fun j => Fin (len' j) → Bool) fun x => (R x.1 x.2.1, F x.1 x.2.1))
    (signs : Poly (Q.on fun j => Fin (len' j) → Bool) fun x => (F x.1 x.2.1).2) :
    HCalls Q (fun i => n i * p i) (fun _ => 1) (fun i => 2 ^ l i) (fun i => 2 * 2 ^ l i - 1) (fun _ => 1) ⊤
      (fun 𝓑 j => shotRun (F j) (R j) (𝓑.socket (n (Q.π j) * p (Q.π j)) 1) (m' j) (l' j)) halfUsed := by
  classical
  subst e e' e''
  have zero : Poly Q.all fun j => visZero (len (Q.π j)) (n (Q.π j) * p (Q.π j)) 1 :=
    .mk (.mk (.mk (.lam (.fin (hQ.poly hlen)) (.const (0 : ZMod 2)))
      (.lam (.fin (hQ.poly (hn.un_mul hp))) (.const false))) (.const false)) (.const _)
  have stages := stg_shotCircuit hQ hn hp hlen hF signs
  have reg : Q.Reg fun j => Vis (len (Q.π j)) (n (Q.π j) * p (Q.π j)) 1 := .prod (.prod (.prod
    (.bits (PolyU.bd (hQ.poly hlen))) (.pi (.fin (hQ.poly (hn.un_mul hp))) .bool)) .bool) (.pi .const .bool)
  obtain ⟨_, _, _⟩ := P02.Turns.Built.circuits
  have whole := (AE.calls_circuit (g := fun _ x => x.1.2) stages (fun _ => le_rfl) reg (.const _) hl zero
    Poly.var.fst.snd (P02.reg_further hQ) P02.poly_further_zero (P02.stg_fourier hQ hm (.un_const 1) hl)).more
    (c' := fun i => 2 * 2 ^ l i - 1) (tight' := halfUsed) (by simp) fun i u ⟨calls, (tests : u.2.1 ≤ _)⟩ => by
      have exact : u.1 false = (2 * 2 ^ l i - 1) * 1 := congrFun calls false
      exact ⟨show 2 * 2 ^ l i - 1 ≤ 2 * u.1 false by omega, show u.2.1 ≤ 2 * 2 ^ l i - 1 by omega⟩
  exact whole.congr fun _ _ => by unfold shotRun; congr!

omit hlen in
/-- P03 (Oblivious circuits): the circuits depend on `p`, `B`, `τ²`, `J`, `h`, `h_ψ`, `ψ` and the error bounds only; the
vector `𝐰` and the vector `μ₀` or the target are read from a register. -/
theorem calls_aeRun {q₀ : ∀ i, Est (n i) × ℚ × ℚ} {q : ∀ j, Est (n (Q.π j)) × ℚ × ℚ} (h₀ : Poly Q.par q₀)
    (hq : Poly Q.all q) (same : ∀ j, ∃ w kind, q j = ({ (q₀ (Q.π j)).1 with w := w, kind := kind }, (q₀ (Q.π j)).2)) :
    HCalls Q (fun i => n i * p i) (fun _ => 1) (fun i => 2 ^ lgT (q₀ i).2.1) (fun i => 2 * 2 ^ lgT (q₀ i).2.1 - 1)
      (fun _ => 1) ⊤ (fun 𝓑 j => aeRun (p (Q.π j)) (𝓑.socket (n (Q.π j) * p (Q.π j)) 1) (q j)) halfUsed :=
  have len j : ((q j).1.finite (p (Q.π j))).len = ((q₀ (Q.π j)).1.finite (p (Q.π j))).len := by
    obtain ⟨w, kind, e⟩ := same j
    rw [e]
    simp only [Est.finite, CoinMap.map, Est.fine]
  have errs j : (q j).2 = (q₀ (Q.π j)).2 := have ⟨_, _, e⟩ := same j; by rw [e]
  calls_shotRun hQ hn hp (Est.polyU_len h₀.fst hp) (lgT.polyU h₀.snd.fst)
    (phaseBits.polyU h₀.snd.fst h₀.snd.snd) (funext len) (funext fun j => by rw [errs]) (funext fun j => by rw [errs])
    (poly_records hq.fst.weaken (hQ.poly hp).weaken .var) (Est.poly_signs hq.fst.weaken (hQ.poly hp).weaken .var)

end

instance : Enc.Injective (Rep ℚ n) := ⟨fun ⟨k, _, _, U, W⟩ ⟨k', _, _, U', W'⟩ e => by
  obtain ⟨⟩ : UnaryNumber.mk k = UnaryNumber.mk k' := Enc.Injective.inj (BinaryTree.cons.inj e).1
  obtain ⟨⟩ : (U, W) = (U', W') := Enc.Injective.inj (BinaryTree.cons.inj e).2
  rfl⟩

/-- A call for a mean, with `n` and `p`. -/
abbrev AnyCall : Type := Σ x : UnaryNumber × UnaryNumber, (meanSig x.1.n).Query

instance : Enc AnyCall := inferInstanceAs (Enc (Σ x : UnaryNumber × UnaryNumber, Est x.1.n × ℚ × ℚ))

/-- The content of the input register: `𝐰`, and `μ₀` or the target with the choice between the `ϑ_j` and `1`. -/
abbrev Vectors (k : ℕ) : Type := (Fin k → ℚ) × ((Fin k → ℚ) ⊕ Bool × (Fin k → ℚ))

/-- The call with other vectors. -/
@[expose]
def withVectors (q : Est n × ℚ × ℚ) (v : Vectors q.1.ψ.k) : Est n × ℚ × ℚ := ({ q.1 with w := v.1, kind := v.2 }, q.2)

private theorem poly_withVectors {Γ : Ctx} {n : Γ.ι → ℕ} {q : ∀ i, Est (n i) × ℚ × ℚ} {v : ∀ i, Vectors (q i).1.ψ.k}
    (hq : Poly Γ q) (hv : Poly Γ v) : Poly Γ fun i => withVectors (q i) (v i) :=
  have e : Poly Γ fun i => let e := (q i).1; (e.B, e.τ2, UnaryNumber.mk e.J, UnaryNumber.mk e.h, UnaryNumber.mk e.hψ,
    e.ψ, e.w, e.kind) := hq.fst
  have rest := e.snd.snd.snd
  PolyT.cons (e.fst.mk (e.snd.fst.mk (e.snd.snd.fst.mk (rest.fst.mk (rest.snd.fst.mk (rest.snd.snd.fst.mk hv))))))
    hq.snd

/-- What the circuit for a call is constructed from: the call without its vectors, and the size of these. -/
@[expose] def outline (q : Est n × ℚ × ℚ) : (Est n × ℚ × ℚ) × ℕ :=
  (withVectors q (0, .inl 0), leafCount (q.1.w, q.1.kind))

theorem brisk_meanAE {Γ : Ctx} {n : Γ.ι → ℕ} {q : ∀ i, Est (n i) × ℚ × ℚ} (hq : Poly Γ q) :
    Brisk Γ (S := fun i => aeSig (n i)) (fun _ => ⊤) fun i => meanAE (q i) := by
  have size := lgT.polyU hq.snd.fst
  have outcome : Small Γ (fun i => ZMod (2 ^ lgT (q i).2.1)) fun _ _ => True := .zmod ((Poly.const 2).nat_pow size)
  refine .bind (.tab (.fin (polyU_reps hq.snd.snd)) (.ask ?_ ?_)) (.step _ (poly_readMean size.weaken .var))
  exacts [hq.weaken, outcome.weaken]

theorem dist_meanAE [P02.Turns] (q : (meanSig n).Query) :
    (meanAE q).Dist (.one fun q : (aeSig n).Query => runLaw β (q.1.finite p).run q.2.1 q.2.2) (meanLawQ p β q) :=
  (Law.tab fun _ => .ask rfl).bind fun _ _ => .step _

variable [HMode] [Phase] [Among]

/-- The algorithm `a n p q` runs the same job `k ε₀'` times; the job is constructed from the outline of `q` and reads
the vectors from a register. -/
@[expose] def Repeats {Y : ∀ n, Est n × ℚ × ℚ → Type} (a : ∀ n (_ : ℕ) q, Alg holeSig (Y n q)) (k : ℚ → ℕ) : Prop :=
  ∃ S : ∀ n, ℕ → (Est n × ℚ × ℚ) × ℕ → HReader, ∀ n p q,
    (a n p q).Lists (.replicate (k q.2.2) ((S n p (outline q)).job (bitsOf (q.1.w, q.1.kind))))

variable [P02.Turns]

/-- The algorithms `r n p q` answer the calls by amplitude estimation. -/
structure MeanQ (r : ∀ n, ℕ → (meanSig n).Query → Alg holeSig ℚ) : Prop where
  fast : HFast (.of AnyCall) (fun x => x.1.1.n * x.1.2.n) (fun _ => 1) (fun x => 2 ^ lgT x.2.2.1)
    (fun x => reps x.2.2.2 * (2 * 2 ^ lgT x.2.2.1 - 1)) fun x => r x.1.1.n x.1.2.n x.2
  dist : ∀ n p q β, Among.ok β.env → (r n p q).Dist (holeLaws β) (meanLawQ p β q)
  sure : ∀ n p q, (r n p q).Sure holeAns (MeanOk q.2.1 q.2.2)
  event : ∀ n p q, (r n p q).Event
  follows : ∀ n p q, Follows (n * p) 1 (meanP p q) (r n p q)
  jobs : Repeats r reps
  runs : ∀ n p q k, (r n p q).total holeAns (fun _ => k) ≤ (reps q.2.2 * k : ℕ)
  sparse : ∀ n p q, (r n p q).Asks holeAns fun J =>
    2 ^ lgT q.2.1 ≤ J.calls ∧ J.calls < 2 * 2 ^ lgT q.2.1 ∧ J.gates.tests < 2 * 2 ^ lgT q.2.1 ∧ J.r = 1

/-- The algorithms `a n p q` run the circuit of Fact A.3 for `𝒜`; it is written first, as the job `J`. -/
private structure RunQ (a : ∀ n (_ : ℕ) (q : (aeSig n).Query), Alg holeSig ((aeSig n).Answer q)) : Prop where
  fast : ∃ J : AnyCall → HJob, Poly (.of AnyCall) J ∧ HFast ((Ctx.of AnyCall).ext _ fun x y => y = J x)
    (fun x => x.1.1.1.n * x.1.1.2.n) (fun _ => 1) (fun x => 2 ^ lgT x.1.2.2.1) (fun x => 2 * 2 ^ lgT x.1.2.2.1 - 1)
    fun x => a x.1.1.1.n x.1.1.2.n x.1.2
  dist : ∀ n p q β, Among.ok β.env → (a n p q).Dist (holeLaws β) (runLaw β (q.1.finite p).run q.2.1 q.2.2)
  event : ∀ n p q, (a n p q).Event
  follows : ∀ n p q, Follows (n * p) 1 (.once fun _ _ 𝓢 => aeRun p 𝓢 q) (a n p q)
  jobs : Repeats a 1
  runs : ∀ n p q k, (a n p q).total holeAns (fun _ => k) ≤ k
  sparse : ∀ n p q, (a n p q).Asks holeAns fun J =>
    2 ^ lgT q.2.1 ≤ J.calls ∧ J.calls < 2 * 2 ^ lgT q.2.1 ∧ J.gates.tests < 2 * 2 ^ lgT q.2.1 ∧ J.r = 1

omit [HMode] [Phase] [Among] [P02.Turns] in
private theorem sparse_of_halfUsed {J : HJob} {l : ℕ}
    (h : J.calls ≤ 2 * 2 ^ l - 1 ∧ (2 * 2 ^ l - 1, J.gates.tally lastRegister) ∈ halfUsed ∧ J.r = 1) :
    2 ^ l ≤ J.calls ∧ J.calls < 2 * 2 ^ l ∧ J.gates.tests < 2 * 2 ^ l ∧ J.r = 1 := by
  obtain ⟨calls, ⟨used : 2 * 2 ^ l - 1 ≤ 2 * J.gates.kinds false, tests : J.gates.tests ≤ 2 * 2 ^ l - 1⟩, regs⟩ := h
  have kinds : J.calls = J.gates.kinds false + J.gates.kinds true := HCirc.calls_eq_kinds
  have pos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  exact ⟨by omega, by omega, by omega, regs⟩

/-- The circuit is constructed from the call without its vectors and from the length of their string. -/
private theorem exists_runQ [Fact HMode.allow] [P02.Turns.Built] : ∃ a, RunQ a := by
  let Γ := Ctx.of (AnyCall × UnaryNumber)
  have known : Poly Γ fun x => x := .self
  have hx : Poly Γ fun x => x.1.1 := known.fst.sigma_fst
  have hq : Poly Γ fun x => (x.1.2 : Est x.1.1.1.n × ℚ × ℚ) := known.fst.sigma_snd
  let Q := (QCtx.of Γ).ext (fun x => Vectors x.1.2.1.ψ.k) fun x v => leafCount v ≤ x.2.n
  have hQ : Q.Ok := (QCtx.Ok.of known.un_leafCount .sz).ext (.of_le (PolyU.bd known.snd) fun _ _ => id)
  let whole (j : Q.all.ι) := withVectors j.1.1.2 j.2.1
  have filled : Poly Q.all whole := poly_withVectors hq.weaken .var
  have circuits := calls_aeRun (q := whole) hQ hx.fst hx.snd hq filled fun j => ⟨j.2.1.1, j.2.1.2, rfl⟩
  obtain ⟨t, -, H, ⟨S, jobs, job, fast⟩, counted⟩ := HCalls.once (Q := Q) (r := fun _ => 1) (o := fun _ => 1)
    (Y := fun j => ZMod (2 ^ lgT (whole j).2.1)) (a := fun x => x.1.1.1.n * x.1.1.2.n)
    (R := fun j _ _ 𝓢 => aeRun j.1.1.1.2.n 𝓢 (whole j)) circuits (dec := fun _ => dec)
    (PolyDec.zmod ((Poly.const 2).nat_pow (lgT.polyU filled.snd.fst))) fun _ => Dec.dec_enc
  let vectors (x : AnyCall) : Vectors x.2.1.ψ.k := (x.2.1.w, x.2.1.kind)
  let split (x : AnyCall) : Q.all.ι :=
    ⟨(⟨x.1, withVectors x.2 (0, .inl 0)⟩, ⟨leafCount (vectors x)⟩), vectors x, le_rfl⟩
  have self : Poly (.of AnyCall) fun x => x := .self
  have call : Poly (.of AnyCall) fun x => (x.2 : Est x.1.1.n × ℚ × ℚ) := self.sigma_snd
  have read : Poly (.of AnyCall) vectors := by poly
  have blank : Poly (.of AnyCall) fun x => (split x).1.1 :=
    PolyT.cons self.sigma_fst (poly_withVectors (v := fun _ => (0, .inl 0)) call (by poly))
  have le : (Ctx.of AnyCall).Le Q.all split := (Ctx.Le.call (blank.mk read.un_leafCount)).cut read fun _ => le_rfl
  let at' n p q := split ⟨(⟨n⟩, ⟨p⟩), q⟩
  let reader n p (b : (Est n × ℚ × ℚ) × ℕ) : HReader :=
    let i : Γ.ι := (⟨(⟨n⟩, ⟨p⟩), b.1⟩, ⟨b.2⟩)
    (S i).after (true :: (Γ.inp i).prefixCode)
  refine ⟨fun n p q => t (at' n p q), {
    fast := ⟨_, job.le le, (fast.le (le.ext.cut .var fun x => x.2.2)).mono (.const 2) (fun x => ?_) fun _ => le_rfl⟩
    dist n p q β env := (H (at' n p q)).2.2 β _ (hasLaw_aeRun β q) env
    event n p q := (H (at' n p q)).1
    follows n p q := (H (at' n p q)).2.1
    jobs := ⟨reader, fun n p q => ?_⟩
    runs n p q := (counted (at' n p q)).1
    sparse n p q := (counted (at' n p q)).2.mono fun J => sparse_of_halfUsed }⟩
  · have pos : 1 ≤ 2 ^ lgT x.1.2.2.1 := Nat.one_le_two_pow
    change 2 ^ lgT x.1.2.2.1 + 1 ≤ 2 ^ lgT x.1.2.2.1 * 2
    omega
  · rw [HReader.job_after, bitsOf_eq]
    exact jobs (at' n p q)

private theorem RunQ.meanQ {a} (h : RunQ a) : MeanQ fun n p q => (meanAE q).subst (a n p) := by
  have asked {n} {q q' : (aeSig n).Query} (o : (meanAE q).Asked ⊤ q') : q' = q :=
    (Asks.bind (ok := (· = q)) (.tab fun _ => .ask rfl) fun _ _ => .step) q' o
  refine {
    fast := ?_
    dist n p q β env := Law.subst (S := aeSig n) (O := fun q => runLaw β (q.1.finite p).run q.2.1 q.2.2)
      (dist_meanAE q) fun q _ => h.dist n p q β env
    sure n p q y o := ?_
    event _ _ _ := trivial
    follows n p q := .calling (ans := ⊤) (fun _ _ _ => trivial) fun q _ => h.follows n p q
    jobs := h.jobs.imp fun S jobs n p q => ?_
    runs n p q k := ?_
    sparse n p q := .subst_asked (ans := ⊤) (fun _ _ _ _ => trivial) fun q' o => asked o ▸ h.sparse n p q }
  · obtain ⟨J, hJ, fast⟩ := h.fast
    let Γ := (Ctx.of AnyCall).ext _ fun x y => y = J x
    let Δ := Γ.query (fun x => aeSig x.1.1.1.n) fun x q => (meanAE x.1.2).Asked ⊤ q
    have self : Poly Γ fun x => x.1 := Poly.self.weaken
    have hq : Poly Γ fun x => (x.1.2 : Est x.1.1.1.n × ℚ × ℚ) := self.sigma_snd
    have call : Δ.Le (.of AnyCall) fun x => ⟨x.1.1.1, x.2.1⟩ := .call (PolyT.cons self.sigma_fst.weaken Poly.var)
    have again := fast.le (call.cut Poly.var.weaken fun x => x.1.2.2.trans (by rw [asked x.2.2]))
    refine .share hJ fun _ => HFast.subst (Γ := Γ) (S := fun x => aeSig x.1.1.1.n)
      (p := fun _ q => 2 * 2 ^ lgT q.2.1 - 1) (brisk_meanAE hq) (again.mono (.const 1) (fun x => ?_) fun _ => le_rfl)
      (fun _ _ _ _ _ => trivial) (fun _ _ => h.event ..) fun ⟨x, _⟩ => ?_
    · simp [asked x.2.2]
    · have costs : Costs (S := aeSig _) ⊤ ⊤ (fun q => 2 * 2 ^ lgT q.2.1 - 1) 0 (meanAE x.2) _ ⊤ :=
        .finish (.tab fun _ => .call trivial) fun _ _ => .step trivial
      simpa using! costs.total
  · obtain ⟨z, -, last⟩ := out_subst.1 o
    exact out_step.1 last ▸ meanOk_readMean z
  · have runs : (meanAE q).Lists _ := .first (.tab fun _ => .ask) fun _ => .step
    simpa [← List.map_eq_flatMap, List.flatMap_map, Enumeration.list] using runs.subst (jobs n p)
  · refine (total_subst_le (ans := ⊤) (p := fun _ => k) (fun _ _ _ _ => trivial) fun q _ => h.runs n p q k).trans
      ?_
    simpa using! (Spends.tab (ans := ⊤) (ok := ⊤) (S := aeSig _) (p := fun _ => k) fun _ => .call trivial).total

/-- The calls for means can be answered by amplitude estimation. -/
theorem exists_meanQ [Fact HMode.allow] [P02.Turns.Built] : ∃ r, MeanQ r :=
  have ⟨_, h⟩ := exists_runQ
  ⟨_, h.meanQ⟩

namespace MeanQ

variable {r} (h : MeanQ r)
include h

/-- A bound for the text holds for the quantum algorithm. -/
theorem prob_subst (hβ : β.Plain) {α : Type} (t : Alg (meanSig n) α) (P) (env : Among.ok β.env := by trivial) :
    (t.subst (r n p)).prob (holeLaws β) P ≤ t.prob (meanTask p (boxLaw p β)).laws P :=
  (prob_subst_dist (O := meanLawQ p β) (fun q _ => h.dist n p q β env) P).trans (prob_one_le hβ t P)

/-- P03, proof of Proposition 11.4, the step «Quantum estimation»: fewer than `2 l T` coherent calls are made. -/
theorem calls_lt {q : (meanSig n).Query} (he : Errs q.2.1 q.2.2) : (r n p q).total holeAns HJob.calls < callsOf q := by
  refine (h.fast.calls ⟨(⟨n⟩, ⟨p⟩), q⟩).trans_lt (Nat.cast_lt.2 ?_)
  rw [callsOf, mul_comm 2 (reps _), mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) he.reps_pos

/-- P03 (Time), (Worst-case bounds), for coherent calls: the time is `c` times a polynomial. -/
theorem subst {Γ : Ctx} {n p : Γ.ι → ℕ} {ε₀ : Γ.ι → ℚ} {R c : Γ.ι → ℝ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg (meanSig (n i)) (γ i)} (ht : Brisk Γ (fun _ => meanAns) t) (hn : PolyU Γ n) (hp : PolyU Γ p)
    (uses : ∀ i, Uses (t i) (ε₀ i) (R i) (c i)) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈c i⌉₊) (fun i => ⌈c i⌉₊) fun i =>
      (t i).subst (r (n i) (p i)) := by
  have calls (i) : (t i).total ⊤ callsOf ≤ ⌈c i⌉₊ :=
    (uses i).callsOf_le.trans (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _))
  have size (i q) (o : (t i).Asked ⊤ q) : 2 ^ lgT q.2.1 ≤ ⌈c i⌉₊ * 1 := by
    have one : callsOf q ≤ ⌈c i⌉₊ := Nat.cast_le.1 (o.le_total.trans (calls i))
    have pos := ((uses i).errs q o).reps_pos
    rw [callsOf] at one
    nlinarith [Nat.zero_le (2 ^ lgT q.2.1)]
  have any {i q} (o : (t i).Asked meanAns q) : (t i).Asked ⊤ q := o.mono fun _ _ _ => trivial
  have each := (h.fast.le (φ := fun x : (Γ.query _ fun i q => (t i).Asked meanAns q).ι =>
    ⟨(⟨n x.1⟩, ⟨p x.1⟩), x.2.1⟩) (Ctx.Le.call (PolyT.cons (hn.weaken.mk hp.weaken) Poly.var))).mono (.const 1)
      (fun x => size x.1 _ (any x.2.2)) fun _ => le_rfl
  exact .subst (p := fun _ => callsOf) ht { each with calls x := (h.calls_lt ((uses _).errs _ (any x.2.2))).le }
    (fun _ _ _ y o _ => h.sure _ _ _ y o) (fun _ _ => h.event _ _ _) fun i => wp_on_le_top.trans (calls i)

/-- (Time), for each call: if no mean is asked for with a better accuracy than `ε₀`, then there are at most `⌈c⌉ / N`
jobs, where `N` is the number `T` for `ε₀`. A job with the number `T ≤ N` has at least `T` calls, `O(T)` calls and
tests, and `T` times a polynomial steps. -/
theorem sparse_subst {Γ : Ctx} {n p : Γ.ι → ℕ} {ε₀ : Γ.ι → ℚ} {R c : Γ.ι → ℝ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg (meanSig (n i)) (γ i)} (ht : Brisk Γ (fun _ => meanAns) t) (hn : PolyU Γ n) (hp : PolyU Γ p)
    (uses : ∀ i, Uses (t i) (ε₀ i) (R i) (c i)) :
    ∃ m, PBd Γ m ∧ ∀ i, let N := 2 ^ lgT (ε₀ i)
      ((t i).subst (r (n i) (p i))).total holeAns (fun _ => N) ≤ ⌈c i⌉₊ ∧ ((t i).subst (r (n i) (p i))).Asks holeAns
        fun J => ∃ T ≤ N, T ≤ J.calls ∧ J.calls + J.gates.tests ≤ 4 * T ∧ J.r = 1 ∧ 1 ≤ T ∧ J.cost ≤ T * m i := by
  have calls (i) : (t i).total ⊤ (callsAt (ε₀ i)) ≤ ⌈c i⌉₊ :=
    (uses i).calls.trans (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _))
  obtain ⟨_, hm, cost⟩ := (h.fast.le (φ := fun x : (Γ.query _ fun i q => (t i).Asked meanAns q).ι =>
    ⟨(⟨n x.1⟩, ⟨p x.1⟩), x.2.1⟩) (Ctx.Le.call (PolyT.cons (hn.weaken.mk hp.weaken) Poly.var))).cost
  obtain ⟨m, hm, le⟩ := hm.of_ext ht.asks
  have sure i q (_ : (t i).Asked meanAns q) : (r (n i) (p i) q).Sure holeAns (meanAns q) :=
    fun y o _ => h.sure _ _ _ y o
  have any {i q} (o : (t i).Asked meanAns q) : (t i).Asked ⊤ q := o.mono fun _ _ _ => trivial
  refine ⟨m, hm, fun i => ⟨((total_subst_le (sure i) fun q o => (h.runs _ _ q _).trans (Nat.cast_le.2 ?_)).trans
    wp_on_le_top).trans (calls i), .subst_asked (sure i) fun q o J asked => ?_⟩⟩
  · rw [callsAt, callsOf, mul_assoc]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have shorter : 2 ^ lgT q.2.1 ≤ 2 ^ lgT (ε₀ i) := Nat.pow_le_pow_right two_pos ((uses i).longest q (any o))
    obtain ⟨many, fewer, tests, regs⟩ := h.sparse _ _ q J asked
    exact ⟨_, shorter, many, by omega, regs, Nat.one_le_two_pow,
      (Nat.cast_le.1 (asked.le_total.trans (cost ⟨i, q, o⟩))).trans (Nat.mul_le_mul_left _ (le i q o))⟩

end MeanQ

end QL.P03
