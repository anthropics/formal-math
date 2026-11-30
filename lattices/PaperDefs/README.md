# PaperDefs: the theorems of the papers

The main theorems of the four papers, and the further theorems, corollaries and propositions that are results in their
own right. Papers 2, 3, 4 have one file each; paper 1 has one for each of its five parts and one for `Cases`, listed in
the head of `P01`. A file begins with what it states; definitions and theorems follow. `Common/` has the general notions, `P01/Notions` and `P01/Hermitian` further notions of paper 1.

Each statement is the definition of a proposition, named after the printed item (`Theorem_…`, `Corollary_…`,
`Proposition_…`) or, without a number, `Abstract_…`, `Statement_…` or a telling name. A statement on an algorithm or a
scheme says that there is a program, or a scheme, with the printed properties and bounds. Programs are chosen before
sizes and inputs. No published theorem is assumed. Guards (`…Exist`) say that some notions are not empty.

**How programs read and write** (`Common/Encodings`, `Common/Programs`). An object is a binary tree in prefix
notation. A program is given this string in words of 64 bits, is told the number of words, and writes a one followed by
the string of its output. Time is the number of steps of the machine, the text of the program included. An oracle is
asked in words of a fixed width (`PolyOracleProgram`) or bit by bit (`Letter`). A number `u` that a program is told besides the
length is a formula in numbers of its input, or `0`; time and word length are polynomial in `u` and the length. The adversary
of an encryption scheme reads a random tape in polynomial time (`PPT`).

**Conventions.** An input holds what the print gives; a value of `Σ n, …` is written with `n`, a structure as its `Enc`
instance says. It is handed over in any number `κ` of words (`Gives`) where the bound is polynomial in the length or
written in `β = 64 κ`, and exactly (`wordsOf`) where the bound is written in `bitSize`. Failure is `none`, and occurs
only where the print has it as an output. A number in unary is `unary n`. A bound that is polynomial in the length is
`FP`, `Maps` or `Outputs`, or, beside explicit bounds, one of their forms with a power of `bitSize`. An explicit bound
is `DeterministicTime` or `QuantumTime`. Memory is named only where the print bounds it. A test is a
map `X → PMF Bool`; a solver is a `RandomFunction`, or a map `X → PMF Y` if it always answers. In comments, `ln` is
Lean's `log` and `log` is `logb 2`, but inside `O(·)`, where the base does not matter.

**Names that look like Mathlib's.** These are defined here: `PMF.prob`, `weighted` (a point mass if the weights do not sum
to a positive real), `pi`; `LinearMap.BilinForm.perp`, `IsSummand`, `IsIndecomposable`; `Crypto.Prog.atStart`. Inside
their namespaces `QL.BinaryTree` and `P01.Sublattice` hide names of Lean or Mathlib.

Paper 1 has further forms of input, oracles, output and time; the heads of its files lead to them.

Differences from the print are in `../docs/departures.md`.

The folder imports Lean's libraries, Mathlib and `CryptoDefs` (the machine). Steps of proofs, remarks and detailed forms
are in `../PaperDetails/`, the proofs in `../proof/QL/Papers/` and `../proof/QL/Named/`. `lake build PaperDefs`, in the
root of the project, builds these statements alone.
