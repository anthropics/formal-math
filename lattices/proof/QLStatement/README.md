# QLStatement: the statements on explicit programs

This folder states the main results of the four papers with the printed algorithms written out, and that a program
executes them. It imports Mathlib (with Batteries), `CryptoDefs`, `PaperDefs` and `PaperDetails` only; `Base/` adds the
notions that only these statements read. The proofs are in `QL/`; `QL/Named/` proves the statements of named programs,
and `lake build` checks them. Paths are read from `proof/`, but `PaperDefs/` and `PaperDetails/` lie in the root of
the project.

The theorems of `QL/Named/` say what holds of which program, and for which sets of gates. Eight predicates are
defined there and are to be read with them: `OverElementary`, `OverStandard`, `Lists` (`Gates`), `OverBoxed`
(`LiftCircuits`), `Programs.Solve` (`PartOne`), `Bounds`, `SolvesIdeals` (`PartFive`), `ForGates` (`P02`). Theorems
marked AUXILIARY are steps below an end theorem and use notions of the library. Statements that name no program are
proved in the folders of the papers.

The other theorems of `QL/Named/` are written in trusted notions and take from the library the named programs and
constants, instances of trusted classes (the method for a cited task, the approximations that a text uses, facts that a
definition needs), and the sets of gates `nine` and `machine` (`QL/Named/Gates`). The command `#named` makes the build
fail if unfolding a named program or constant reaches an axiom such as `Classical.choice` or an opaque constant outside
Lean's own libraries (`QL/Extract/Closed`). Values shown by `#eval` come from compiled code with four `implemented_by`
replacements (`QL/Extract/Memo`, `QL/Host/Oblivious/Load`), on which no theorem depends.

A general notion stands in `Base/` or in `Common/`, in a namespace named after its subject (`Layout`,
`Operator`).
Some notions of paper 1 stand here and, in plainer words, in `PaperDefs/P01` or `PaperDetails/P01`; `QL/Papers/P01` joins them:
`Sieve.Circuits` is `GivenCircuits` (the map `toCircuits`, the theorem `hide_iff`); `Circuits.boxed` is, by definition,
`toCircuits` of `givenWithGate`; for a Gram matrix `Gamma.signs` is `hiddenSubgroup` (`hiddenSubgroup_iff`); the texts
`Approx.approx`, `Descent.descentOn`, `RankTwo.rankTwo` of Part 3 follow `approx`, `descent`, `rankTwo`
(`approx_refines`, `descent_refines`, `rankTwo_refines`).
Circuits with measurements and advice (`PaperDefs/Common/Circuits`, `Tie/Given/Copies`) stand in `Density`, after density operators.

## Three tiers

1. **The main line.** The main theorems (files listed at the end) and the objects and problems that they read, outside
   the folders `Text/`. They use the notions of `PaperDefs/` and `PaperDetails/`, of `Base/{Data, Math, Registers, Machine, Lattice,
   Number, Model, Boolean}` and of `Base/RealModel`.
2. **Lemmas and side claims.** `Lemmas/`: intermediate statements that assert an algorithm, a circuit
   or a reduction, and the notions that the lemmas read. `Side/`: the same for remarks and claims of abstracts,
   introductions and the running text. A lemma or claim that names no program is stated once, as a theorem of `QL/`
   whose doc begins with `PAPER` (`grep -rn -e '-- PAPER' QL`) and gives its place in the paper. A doc that begins with `GUARD`
   marks a theorem in the same words that no paper prints: what a trusted definition means, that two forms of a notion
   agree, or that a notion can be met. `CONSISTENCY` marks a check of the same kind in the words of the library,
   `CLOSING` and `OPENING` the rules that pass from the forms of the library to a trusted notion and back.
   A mark on a sentence of running text states the arithmetic or the fact on lattices that the sentence uses.
3. **Texts of the algorithms.** The folders `Text/`: the algorithms, circuits and constructions as the papers print
   them, line by line, with the data that they read. Those of which a statement of `PaperDefs/` or `PaperDetails/`
   speaks stand there and are imported; where they stand there as a function, a relation or a law, the text with its records
   stands here as well. The languages of the texts begin in `PaperDetails/Common/Alg` and `PaperDetails/Common/Text` and go on
   in `Base/Tie/Text` and `Base/Tie/Party`. `Base/Routines` has the routines that several papers call, and
   `Base/Tasks` the tasks that the papers cite without a procedure (any method that meets the specification), but for
   those that `PaperDetails/` reads (`PaperDetails/Common/{Reduce, Bases, RatLattice, Tasks, Linear, Spans, Gram}`).
   Where the whole algorithm takes more than polynomial time, a clause `Quick…` (`Base/Tasks/Quick`) bounds the time of
   the method: in the statement, or, if `QL/Named` puts in the method of the library, in a theorem `…quick…_named`.

Some definitions stand in namespaces of Lean, Mathlib or `CryptoDefs`: `Matrix.{op, frob, lin, projOn, dilation}`,
`Submodule.perp`, `PMF.avg`, `Measure.Coupled`, `UnitAddCircle.rep`, `List.chunks`, `Prog.{behind, later}`,
`Instr.later`; those of `PaperDefs/` and `PaperDetails/` are listed in their READMEs. Inside the namespace of a paper or
subject, a name of ours hides one of Mathlib (`P02.Ideal`, `P03.fourier`,
`QL.Rep`, `QL.Path`, `QL.Inner`, several `slope`, `measure`, `Sub`); `#check` shows which is meant.

A statement on an algorithm has two parts: what the program achieves (output, probability, time, space), and a clause
«the program executes the text». The clause binds what a run shows: the recorded values, the calls with their answers,
the coins, and their order; the work between two such events is free (`QL/Consistency/Runs/Limits`). The named programs
are extracted from the proofs of their time bounds, one piece of code for each rule of the proof; the hosts of given
programs are written by hand, in the languages of `Crypto/`.

The statements of `PaperDefs/P01/Cases` and `PaperDetails/P01/Cases` are proved in `QL/Minimal` and closed in
`QL/Named/Minimal…`, each with a named program (`secretFinder`, `kernelFinder`, `generalSecretFinder`, `basisFinder`,
`summandFinder`, `gramUnitFinder`, `MLKEMLike.keyFinder`, `MLKEMLike.messageFinder`, `MLDSALike.keyFinder`). That these
programs execute the printed algorithms is stated in `P01/Witnesses`.

## What time and memory mean

The formats of time are tied to the textbook in `QL/Consistency/`: `FP` is polynomial time on Turing machines
(`Turing/Basic`), and `InP`, `InNP`, `PPT` and `QPT` are defined through it; `DeterministicTime`, `RandomizedTime` and
`QuantumTime` with a polynomial bound are `FP`, `PPT` and `QPT` (`QL/Quantum/Built/Formats`, `Turing/Promise`); BQP and
PSPACE are those of `ConsistencyDefs` (`Quantum`, `Turing/Space`); classical programs with a coin and an oracle are
probabilistic oracle Turing machines (`Turing/Oracle`, `Turing/Program`, `Turing/Several`), and the results of paper 4
are stated for these machines as well (`Turing/Papers`).

An object is written as a tree in prefix notation; `leafCount` is the number of leaves, and the string has
`bitSize = 2 leafCount - 1` bits. For «`β` bits» the statements bound one of the two by `β`.

The law of an output or of an answer is read off the words that begin with its code. A number in unary is written `UnaryNumber.mk n`, `unary n` or as a list of `n`
zeros; the three codes are equal (`Consistency.unary_spellings` in `QL/Quantum/Built/Formats`).

There are three types of circuits: Boolean circuits (`Circuit`, `BoolCircuit`),
quantum circuits with registers for input and output (`QuantumCircuit`; papers 1, 2, 3), whose input is only
a control (`QuantumCircuit.WellFormed`), and lists of gates and measurements without this rule (`Density.StepList`; papers 2, 3).

An address costs its words when it is loaded or copied; reading, writing, comparing and adding a word cost one step at
any address, and a cell weighs one word. A call that a host passes on for its guest costs what the call of the host costs.

The routines that texts read as values (Gram-Schmidt data of a Gram matrix, reduced bases, the nearest plane, Hermite
and echelon forms, canonical bases, solutions of linear systems, projections, roots) are stated in textbook form in
`QL/Algo/Readings`.

## The forms of the clause (`Base/Tie`)

| Form | File | What it says |
| --- | --- | --- |
| `Alg`, `Alg.step`, `Behavior`, `Alg.Shown` | `PaperDetails/Common/{Alg/Basic, Behavior}`, `Text/Basic` | A text: steps with marks and values, calls, loops; the events that an execution shows. A mark gives the printed place; in a cited text it begins with a number for the work (the head of the file names it), so that it differs from the marks of the callers. |
| `Alg.Out`, `chance`, `Distributed`, `Expects`, `LasVegas`, `mean`, `Logs` | `PaperDetails/Common/Alg/*`, `Text/*` | What a text means without a machine: outputs, laws, expected costs, the log of its loops (entered, another round). |
| `Executes` | `Run/Trace` | Each halting branch of the program shows the events of an execution of the text, in order. |
| `Voices`, `Withholds` | `PaperDetails/Common/Recorder` | The program with its calls of the recorder put in; the name of the recorder is not handed on to a guest. |
| `MapsBy`, `RunsText`, `FPByText`, `BehavesOn`, `PolyOracleProgram.Executes*`, `PolyOracleProgram.Behaves`, `PolyQuantumProgram.Behaves` | `Run/Trace` | `Executes` in the formats of the bounds for time. |
| `BitwiseOracleProgram.Executes` | `Run/Untold` | `Executes` for programs whose time depends on a number that they are not told. |
| `Behavior.unless`, `Alg.Strays`, `Misled` | `Run/Strays` | What is excused: exchanges that no allowed oracle makes. |
| `Display.program`, `Behavior.guest` | `Guest/Called` | Calls of a given program: the exchanges of its run are seen and the answer is its output. |
| `Bounded.Untold` | `PaperDetails/Common/Oracle` | The program overwrites the number `u` that it is told in its first step; `u` bounds the time and fixes the width, hence the address, of an oracle's answer; in the statements it is a function of the input. Checks: `Bounded.Untold.step_start`. |
| `QRunner`, `BitwiseOracleProgram.Coherent`, `BitwiseOracleProgram.Follows` | `Given/Untold` | Programs with a given circuit, on the quantum machine and with coherent calls, whose time depends on a number that they are not told. |
| `ByLetters`, `BitwiseOracleProgram.Confers`, `Converses`, `Finds`, `VegasByLetters`, `BegunByLetters` | `Run/Letters`, `PaperDefs/Common/Programs`, `PaperDetails/{Common, P01}/Letters` | Queries and answers travel bit by bit; the program is not told how long an answer may be. |
| `AsksInBits` | `Run/Replies` | The same for a deterministic program and a function as the oracle, with a time that depends on the answers. |
| `Letter.clerk`, `served` | `Guest/Clerk` | A program whose messages travel bit by bit is run inside a text that answers its queries, with one count of steps for both. |
| `RunQuery.seen` | `Circuit/Clocked` | A given quantum program is executed: its gates and measurements are carried out in turn, with the outcomes that the machine finds; its states and the number of its steps are recorded at the end. |
| `Plugged` | `Base/Machine/Guest/Plugged` | One host serves every given program. |
| `HostsLetters` | `Guest/Desk` | One host runs a program and answers its messages to a second oracle by runs of a second program; messages travel bit by bit, and no width is told (`SolvesByLetters`, `Consulting`, `Relays`); the expected times add, up to the lengths of the texts, the time to compute the room for the output and a power of the lengths once, the room for the result at each run of the second program, a constant times the words of an address on the time of the first program; the steps of the second count once. |
| `HasRun`, `Copies`, `Glue` | `Base/Model/Listing` | A classical program writes circuits line by line, and an oracle runs them; a template written out for a given circuit. |
| `HandsOver`, `WritesOut` | `Guest/HandOver`, `Given/Listed` | After its first events a program behaves as another one does; one host relays the events of every program with coherent calls, with the circuits written out, each in one or more queries. |
| `Passage`, `Itinerary`, `Tabulates` | `Party/Course` | A run state by state; the list of all states of a given program, which a text records in one line. |
| `Alg.forSteps`, `PolyOracleProgram.clocked`, `stopped` | `Guest/Clocked` | A program is run inside a text and stopped at a bound for its steps; each transition that is no call of an oracle or of the recorder records the steps that are left, the position and what was assigned. |
| `Alg.forTotal`, `Sampler.total` | `Guest/Clocked`, `P01/Text/Two/Total` | The same with one count for the program and for the executions that answer its calls, which get the steps that are left. |
| `Code.Run`, `Draw`, `RunQ`, `PolyOracleProgram.RunBy`, `RunAs`, `ComputesOn`, `RunAlone`, `RunPlain`, `Printed.running` | `Party/Course`, `Guest/Passage`, `Given/{Applying, Running}` | The run of a given program is a text that records all its states; the circuit for it. `ComputesOn`: time, queries and output of a deterministic program as long as the answers are correct. |
| `Compiles`, `Holding` | `Circuit/Stages` | Gates fall into segments, one for each printed stage; recorded values lie on qubits. |
| `given`, `computing`, `tidy`, `Trial.knowing`, `rotation`, `qubitByQubit`, `fourierTransform`, `Means.Quick` | `Circuit/{Computed, Gates, Quick}` | The stages from which printed circuits are built: classical computations with their uncomputation, rotations, the preparation of states, the Fourier transform; their words are computed in polynomial time. |
| `InputTrial.RunBy`, `RunsOnInputs` | `Circuit/{Inputs, Banks, Formats}` | The qubits of the machine carry out a printed circuit: one list of gates and resets serves all inputs. |
| `Program.RunsGiven`, `VegasGiven`, `ReturnsGiven` | `Circuit/Formats` | For an object that is given in words: the program executes a text whose calls are such runs, within bounds in the number of bits of these words; the same for time and law alone. |
| `Display.alone`, `CircuitQubits`, `Placed.Contain`, `PurifiesOn`, `Alg.expected` | `Circuit/{Alone, Counted, Purified, Expected}`, `Run/Stretches` | Qubits are held by the runs of the circuits only, and their number; the copies of a named circuit in a list of gates; one unitary form for all inputs; expected numbers of calls and rounds. |
| `PolyOracleProgram.Unrolls`, `PolyOracleProgram.UnrollsPerCall`, `PolyQuantumProgram.Applies` | `Given/Applied` | A program finds a given circuit as a listing, is told only the length of its input and the size of the circuit, and writes out the circuits that call it, or applies them to qubits word by word, with at most `Q` copies of the given circuit and of its inverse: in time linear in this size, or (`UnrollsPerCall`, on the input filled up with zeros) a polynomial plus a multiple of this size for each call. Checks: `QL/Consistency/Circuits/Gatewise`, `QL/Quantum/Closings/Untold`. |
| `BitwiseOracleProgram.Sends`, `SendsWritten`, `sentDisplay` | `Given/{Sent, Copies}` | A program is given a circuit without advice in its input, writes each template of a text out with copies of it (`Copies`) and has the result run gate by gate, in time polynomial in the input and in a number that it is not told (check: `QL/Consistency/Circuits/Copies`). |
| `CarriesOut`, `AppliesOn`, `Builds`, `Template.Applies` | `Circuit/{Written, Applied}`, `Given/AppliedCalls` | A written list of gates (for `CarriesOut`: of gates and measurements) carries out a printed circuit; a program lists it operation by operation. |
| `Construction.writtenIn`, `Printed.afterWriting` | `Given/Written` | A circuit that is built from a given circuit is written down once; what was written is applied in all later calls. |
| `Caller.party` | `Circuit/Rounds` | A classical party inside a circuit: circuits answer its queries, measurements are deferred. |
| `Template.CarriesOut`, `Template.Measures`, `Template.Inserted` | `Given/{Several, Inserted}` | A circuit of gates and copies of several given circuits carries out a printed circuit, with the measurements deferred or put among its steps. |
| `Socket.Implements`, `Template.Runs`, `PolyOracleProgram.Follows`, `FollowsOver`, `FollowsOn` | `Circuit/Socket`, `Given/{Templates, Scripts, Copies}` | Circuits around a given circuit, over other gates, on copies of advice. |
| `Template.socket`, `Printed.clocked`, `PolyQuantumProgram.AppliesInTurn`, `Enacts`, `QProg.FollowsOver` | `Given/{Control, Unbounded, Inside}` | A template is run step by step; an algorithm with coherent calls is stopped at its time bound, makes rounds without a bound (at most `Q j` copies in the round `j`; checks: `Consistency.first_of_inTurn`, `shown_of_appliesInTurn`), or stands inside a circuit. |
| `Alg.unfold`, `BoolCircuit.RunsAlg` | `Party/{Unfold, Wires}`, `PaperDetails/Common/Text` | A text with loops as a process with draws and queries; the same tie for circuits. |
| `BoolCircuit.Records`, `Runs` | `Party/Wires` | A Boolean circuit carries out a text: the records stand on wires that are chosen before the input. The output is fixed by a clause beside it; a text without records asks nothing. |
| `Coined`, `PolyOracleProgram.Enacts`, `Taped` | `Party/{Coined, Marks}` | Draws from arbitrary laws are made from fair bits within `ε`. |
| `serve`, `via`, `majority`, `PolyOracleProgram.NonAdaptive` | `Run/{Asking, NonAdaptive}` | Queries answered by texts, repeated runs, queries fixed in advance. |

Clauses speak of runs that halt; halting, time and success stand beside each clause. In circuits, a classical stage is
seen by the values that are held after it, an uncomputation by the stage `clean`, and an erasure at the end of the
circuit or run; the gates inside a stage are free.

## Lines

Lines are counted without the license headers. The main line is counted by imports: the files below and all that they import, without the texts. The
2,502 theorems of `QL/` that are marked `PAPER` are not counted.
Neither are the files of `PaperDefs/` (6,632 lines, 2,224 of them in `Common`) and `PaperDetails/` (13,047 lines).

| Folder | Main line | Lemmas and side claims | Texts | Named programs |
| --- | --- | --- | --- | --- |
| `Base` | 8,263 (4,388 in `Tie`) | 1,024 | 3,337 |  |
| `Cited` | 1,070 | 106 | 4,208 | Cited, CitedCvp, CitedLwe, CitedReductions, CitedRegev, CitedSearch, CitedSis |
| `PaperDefs/P01/Cases`, `PaperDetails/P01/Cases` | | | | MinimalDSA, MinimalGeneral, MinimalGram, MinimalKEM, MinimalKEMMessage, MinimalLWE, MinimalRotation, MinimalSIS, MinimalUnits |
| `P01` | 8,859 | 8,312 | 9,205 | the files not named after another paper |
| `P02` | 1,229 | 2,980 | 3,922 | P02, P02Coins, P02Factors, P02Facts, P02Hermite, P02Inner, P02Precision, P02Prep, P02Shortest, P02Step, P02Tests, P02Through, P02Towers, Through |
| `P03` | 2,422 | 1,932 | 3,870 | P03, P03App, P03Finite, P03Front, P03Levels, P03One, P03Side, P03Steps, P03Two, Papers03 |
| `P04` | 479 | 794 | 847 | P04 |
| all | 22,322 | 15,148 | 25,389 | |

## The files of the main theorems

- `Cited`: ALS21, BLPRS13, Bab16, Followed, LM09, MP13, Mic08, PRS17, Reaches, Reg09
- `P01`: Abstract (the claims of the abstract), PartOne, PartTwo, PartThree, PartFive, TheoremD, Ends, Performs,
  Classical, Ideals, Qubits, Slopes, Applications, Conjectures, Witnesses, Tables, Keys/MLDSA, Keys/MLKEM,
  Keys/ModuleLWE, Keys/Search
- `P02`: PartOne, PartTwo, PartThree, EndsThree, SearchLWE
- `P03`: PartOne, PartTwo, Solvers, Better, Improve, Limits
- `P04`: Main, Reals, Turing

## Keys of cited works

Keys are those of the papers' bibliographies, with these differences: ALNS20 = ALNSD20, ALS21 = ALSD21, BLPRS13 = BLP+13,
FIMSS14 = FIM+14, FPS22 = FPMS22, GN08 = GN08a of paper 3, MS20 = MSD20, OD14 = O'D14, PRS17 = PRSD17, PS21 = PMS21,
RS23 = RSD26, RS24 = RSD24, SD16 = SD16a. Cited in proofs only: Ben18 (Bennett, A block enumeration technique for lattice
basis reduction, 2018), DORS08 (Dodis, Ostrovsky, Reyzin, Smith, Fuzzy extractors), FHL80 (Furst, Hopcroft, Luks,
Polynomial-time algorithms for permutation groups), Neu17 (Neumaier, Bounding basis reduction properties).
