/-!
# PSImp.Basic: the language IMP

Read this file first. Do not edit it.

All values are natural numbers. Subtraction is TRUNCATED: `3 - 5 = 0`.
-/

namespace PSImp

/-- A state maps every variable name to a natural number. -/
abbrev State := String → Nat

namespace State

def empty : State := fun _ => 0

def update (st : State) (x : String) (v : Nat) : State :=
  fun y => if y = x then v else st y

@[simp] theorem update_same (st : State) (x : String) (v : Nat) :
    update st x v x = v := by
  simp [update]

@[simp] theorem update_other (st : State) (x y : String) (v : Nat) (h : y ≠ x) :
    update st x v y = st y := by
  simp [update, h]

@[simp] theorem update_self (st : State) (x : String) :
    update st x (st x) = st := by
  funext y
  by_cases h : y = x <;> simp [update, h]

end State

/-! ## Syntax -/

inductive AExp where
  | num   : Nat → AExp
  | var   : String → AExp
  | plus  : AExp → AExp → AExp
  | minus : AExp → AExp → AExp
  | mult  : AExp → AExp → AExp
  deriving Repr, DecidableEq

inductive BExp where
  | tt  : BExp
  | ff  : BExp
  | eq  : AExp → AExp → BExp
  | le  : AExp → AExp → BExp
  | not : BExp → BExp
  | and : BExp → BExp → BExp
  deriving Repr, DecidableEq

inductive Com where
  | skip   : Com
  | assign : String → AExp → Com
  | seq    : Com → Com → Com
  | ifte   : BExp → Com → Com → Com
  | loop   : BExp → Com → Com
  deriving Repr, DecidableEq

/-! ## Evaluation of expressions (as functions) -/

def aeval (st : State) : AExp → Nat
  | .num n     => n
  | .var x     => st x
  | .plus a b  => aeval st a + aeval st b
  | .minus a b => aeval st a - aeval st b
  | .mult a b  => aeval st a * aeval st b

def beval (st : State) : BExp → Bool
  | .tt      => true
  | .ff      => false
  | .eq a b  => aeval st a == aeval st b
  | .le a b  => decide (aeval st a ≤ aeval st b)
  | .not b   => !(beval st b)
  | .and a b => beval st a && beval st b

/-! ## Big-step semantics of commands -/

/-- `CEval c st st'`: running `c` from state `st` terminates in state `st'`. -/
inductive CEval : Com → State → State → Prop where
  | skip {st : State} :
      CEval .skip st st
  | assign {st : State} {a : AExp} {n : Nat} {x : String} :
      aeval st a = n → CEval (.assign x a) st (State.update st x n)
  | seq {c1 c2 : Com} {st st' st'' : State} :
      CEval c1 st st' → CEval c2 st' st'' → CEval (.seq c1 c2) st st''
  | ifTrue {b : BExp} {c1 c2 : Com} {st st' : State} :
      beval st b = true → CEval c1 st st' → CEval (.ifte b c1 c2) st st'
  | ifFalse {b : BExp} {c1 c2 : Com} {st st' : State} :
      beval st b = false → CEval c2 st st' → CEval (.ifte b c1 c2) st st'
  | loopFalse {b : BExp} {c : Com} {st : State} :
      beval st b = false → CEval (.loop b c) st st
  | loopTrue {b : BExp} {c : Com} {st st' st'' : State} :
      beval st b = true → CEval c st st' → CEval (.loop b c) st' st'' →
      CEval (.loop b c) st st''

/-! ## A few sanity checks -/

#eval aeval State.empty (.plus (.num 2) (.mult (.num 3) (.num 4)))   -- 14
#eval aeval State.empty (.minus (.num 3) (.num 5))                   -- 0 (truncated!)
#eval beval State.empty (.and (.le (.num 1) (.num 2)) (.not .ff))    -- true
end PSImp
