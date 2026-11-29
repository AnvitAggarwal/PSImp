# PSImp: Verified Optimizers and a Verified Compiler (Lean 4)

Problem set for the Lambda PLT group, adapted from Software Foundations
(Imp and Equiv chapters). See the accompanying problem-set document.

    lake build        # should print only "declaration uses 'sorry'" warnings

Files, in order:

- PSImp/Basic.lean             language, semantics (read first; do not edit)
- PSImp/Part1_Optimize.lean
- PSImp/Part2_StackCompiler.lean
- PSImp/Part3_Relational.lean
- PSImp/Part4_Equiv.lean
- PSImp/Part5_FoldCom.lean

Replace each `sorry` with a proof (or a definition, for stubs).
A sorry'd lemma may still be used in later proofs.
