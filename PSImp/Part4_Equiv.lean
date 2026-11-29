import PSImp.Basic

/-!
# Part 4: Program equivalence

SF source: Equiv (Programming Language Foundations).

Hints:
* `cases h` inverts a derivation `h : CEval c st st'` when `c` is built from a
  constructor (e.g. `.skip`, `.seq ..`).
* For induction on a derivation where the command index is not a variable,
  generalize first:  `generalize hc : Com.loop b c = c' at h; induction h ...`
* `hb st : beval st b = beval st .tt`; `simp [beval] at ...` can simplify it.
-/

namespace PSImp

def AEquiv (a a' : AExp) : Prop := ∀ st, aeval st a = aeval st a'
def BEquiv (b b' : BExp) : Prop := ∀ st, beval st b = beval st b'
def CEquiv (c c' : Com) : Prop := ∀ st st', CEval c st st' ↔ CEval c' st st'

/-! ## Core exercises -/

theorem skip_left (c : Com) : CEquiv (.seq .skip c) c := by
  sorry

theorem skip_right (c : Com) : CEquiv (.seq c .skip) c := by
  sorry

theorem seq_assoc (c1 c2 c3 : Com) :
    CEquiv (.seq (.seq c1 c2) c3) (.seq c1 (.seq c2 c3)) := by
  sorry

theorem ifte_true_simple (c1 c2 : Com) : CEquiv (.ifte .tt c1 c2) c1 := by
  sorry

theorem ifte_true {b : BExp} {c1 c2 : Com} (hb : BEquiv b .tt) :
    CEquiv (.ifte b c1 c2) c1 := by
  sorry

theorem ifte_false {b : BExp} {c1 c2 : Com} (hb : BEquiv b .ff) :
    CEquiv (.ifte b c1 c2) c2 := by
  sorry

theorem swap_ifte_branches (b : BExp) (c1 c2 : Com) :
    CEquiv (.ifte b c1 c2) (.ifte (.not b) c2 c1) := by
  sorry

theorem identity_assignment (x : String) :
    CEquiv (.assign x (.var x)) .skip := by
  sorry

theorem assign_aequiv {x : String} {e : AExp} (h : AEquiv (.var x) e) :
    CEquiv .skip (.assign x e) := by
  sorry

theorem loop_false {b : BExp} {c : Com} (hb : BEquiv b .ff) :
    CEquiv (.loop b c) .skip := by
  sorry

theorem loop_unrolling (b : BExp) (c : Com) :
    CEquiv (.loop b c) (.ifte b (.seq c (.loop b c)) .skip) := by
  sorry

/-! ## A non-equivalence -/

theorem assign_not_equiv :
    ¬ CEquiv (.assign "X" (.num 1)) (.assign "X" (.num 2)) := by
  sorry

/-! ## Harder exercises -/

/-- A loop whose condition is always true never terminates. -/
theorem loop_true_nonterm {b : BExp} {c : Com} (hb : BEquiv b .tt)
    (st st' : State) : ¬ CEval (.loop b c) st st' := by
  sorry

theorem loop_true {b : BExp} {c : Com} (hb : BEquiv b .tt) :
    CEquiv (.loop b c) (.loop .tt .skip) := by
  sorry

/-! ## Equivalence is an equivalence, and a congruence -/

theorem CEquiv.refl (c : Com) : CEquiv c c := by
  sorry

theorem CEquiv.symm {c c' : Com} (h : CEquiv c c') : CEquiv c' c := by
  sorry

theorem CEquiv.trans {c c' c'' : Com} (h1 : CEquiv c c') (h2 : CEquiv c' c'') :
    CEquiv c c'' := by
  sorry

theorem assign_congr {x : String} {a a' : AExp} (h : AEquiv a a') :
    CEquiv (.assign x a) (.assign x a') := by
  sorry

theorem seq_congr {c1 c1' c2 c2' : Com} (h1 : CEquiv c1 c1') (h2 : CEquiv c2 c2') :
    CEquiv (.seq c1 c2) (.seq c1' c2') := by
  sorry

theorem ifte_congr {b b' : BExp} {c1 c1' c2 c2' : Com}
    (hb : BEquiv b b') (h1 : CEquiv c1 c1') (h2 : CEquiv c2 c2') :
    CEquiv (.ifte b c1 c2) (.ifte b' c1' c2') := by
  sorry

/-- The hardest of the congruences: needs induction on the derivation. -/
theorem loop_congr {b b' : BExp} {c c' : Com}
    (hb : BEquiv b b') (hc : CEquiv c c') :
    CEquiv (.loop b c) (.loop b' c') := by
  sorry

end PSImp
