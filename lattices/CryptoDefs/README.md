# The trusted definitions

This directory and `../CryptoDefs.lean` hold the trusted text of the library (the machine,
finite probability, resources and problems, complexity, host programs, the asymptotic notions). It imports Mathlib, Batteries and
no other folder of the project. The modules are named `CryptoDefs.*`; the declarations inside have `Crypto.*` names.

Build the definitions alone, in the root of the project:

    lake exe cache get && lake build CryptoDefs
