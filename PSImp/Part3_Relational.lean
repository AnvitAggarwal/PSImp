import PSImp.Basic

/-!
# Part 3: Relational semantics

SF source: Imp, `aevalR` and the extended-expression exercises.
-/

namespace PSImp

/-- `AEvalR st a n`: under `st`, `a` evaluates to `n`. -/
inductive AEvalR (st : State) : AExp → Nat → Prop where
  | num (n : Nat) : AEvalR st (.num n) n
  | var (x : String) : AEvalR st (.var x) (st x)
  | plus {a b : AExp} {n m : Nat} :
      AEvalR st a n → AEvalR st b m → AEvalR st (.plus a b) (n + m)
  | minus {a b : AExp} {n m : Nat} :
      AEvalR st a n → AEvalR st b m → AEvalR st (.minus a b) (n - m)
  | mult {a b : AExp} {n m : Nat} :
      AEvalR st a n → AEvalR st b m → AEvalR st (.mult a b) (n * m)

/-- Exercise 3.1.
Hints: `→` by induction on the derivation; `←` by `intro h; subst h` and
induction on `a`. -/
theorem aeval_iff_aevalR (st : State) (a : AExp) (n : Nat) :
    AEvalR st a n ↔ aeval st a = n := by
  sorry

inductive BEvalR (st : State) : BExp → Bool → Prop where
  | tt : BEvalR st .tt true
  | ff : BEvalR st .ff false
  | eq {a b : AExp} {n m : Nat} :
      AEvalR st a n → AEvalR st b m → BEvalR st (.eq a b) (n == m)
  | le {a b : AExp} {n m : Nat} :
      AEvalR st a n → AEvalR st b m → BEvalR st (.le a b) (decide (n ≤ m))
  | not {b : BExp} {v : Bool} :
      BEvalR st b v → BEvalR st (.not b) (!v)
  | and {a b : BExp} {v w : Bool} :
      BEvalR st a v → BEvalR st b w → BEvalR st (.and a b) (v && w)

/-- Exercise 3.2. -/
theorem beval_iff_bevalR (st : State) (b : BExp) (v : Bool) :
    BEvalR st b v ↔ beval st b = v := by
  sorry

/-! ### Exercise 3.3: division and nondeterminism

`AExp'` adds `div` and a nondeterministic `any`, which may evaluate to any
number. -/

inductive AExp' where
  | num  : Nat → AExp'
  | plus : AExp' → AExp' → AExp'
  | div  : AExp' → AExp' → AExp'
  | any  : AExp'

inductive AEvalR' : AExp' → Nat → Prop where
  | num (n : Nat) : AEvalR' (.num n) n
  | plus {a b : AExp'} {n m : Nat} :
      AEvalR' a n → AEvalR' b m → AEvalR' (.plus a b) (n + m)
  /-- `a / b` evaluates to `k` when `b`'s value `m` is positive and `m * k = n`. -/
  | div {a b : AExp'} {n m k : Nat} :
      AEvalR' a n → AEvalR' b m → 0 < m → m * k = n → AEvalR' (.div a b) k
  | any (n : Nat) : AEvalR' .any n

theorem div_example : AEvalR' (.div (.num 6) (.num 2)) 3 := by
  sorry

theorem any_evaluates_to_everything (n : Nat) : AEvalR' .any n := by
  sorry

theorem any_plus_one (n : Nat) (h : 1 ≤ n) :
    AEvalR' (.plus .any (.num 1)) n := by
  sorry

/-- Division by zero has no value. Hint: `intro h; cases h` and look at what the
inversion of the second premise tells you about `m`. -/
theorem div_by_zero_stuck (n : Nat) : ¬ AEvalR' (.div (.num 1) (.num 0)) n := by
  sorry

/-! ### Exercise 3.4 (written, 3-5 sentences)

Why can `AExp'` be given a relation `AEvalR'` but not a function
`aeval' : AExp' → Nat`? What changes if you try to make it a function
(returning `Option Nat`, a set of results, or a default value)? What does each
option lose?

Your answer here:
-/

end PSImp
