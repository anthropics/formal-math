# ConsistencyDefs: the textbook notions

Turing machines, uniform families of circuits, oracles, strings and classes. In these notions `../Challenge/Machine.lean`
states that the machine of `../CryptoDefs/` agrees with the textbook:

- Its P, BPP, PSPACE and BQP are those of Turing machines and uniform circuits (`machine_eq_standard`); so are the
  functions computed in polynomial time or space, and promise BQP.
- For any time `T` and space `S`, a Turing machine follows a classical program in time `T S³` and space `S²`, and a
  uniform family of circuits follows a quantum program with polynomial overhead.
- P ⊆ BPP ⊆ BQP and P ⊆ PSPACE; P^P = P, BPP^BPP = BPP, PSPACE^PSPACE = PSPACE, BQP^BQP = BQP.
- Space, qubits and queries are at most time, and a host cannot interrupt its guest before the guest's first call.

The folder imports Mathlib and `CryptoDefs` only. The proofs are in `../proof/CryptoConsistency/`.
