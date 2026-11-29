import PSImp.Basic

/-!
# Part 2: A stack-machine compiler

SF source: Imp, "Additional Exercises" (stack compiler).

The top of the stack is the HEAD of the list. A binary instruction pops `n`
(top, right operand) then `m` (left operand) and pushes `m ⊕ n`.
If the stack has fewer than two elements, the instruction leaves it unchanged.
-/

namespace PSImp

inductive SInstr where
  | push  : Nat → SInstr
  | load  : String → SInstr
  | plus  : SInstr
  | minus : SInstr
  | mult  : SInstr
  deriving Repr, DecidableEq

def binop (f : Nat → Nat → Nat) (stk : List Nat) : List Nat :=
  match stk with
  | n :: m :: rest => f m n :: rest
  | _              => stk

def sStep (st : State) (stk : List Nat) : SInstr → List Nat
  | .push n => n :: stk
  | .load x => st x :: stk
  | .plus   => binop (· + ·) stk
  | .minus  => binop (· - ·) stk
  | .mult   => binop (· * ·) stk

def sExecute (st : State) : List Nat → List SInstr → List Nat
  | stk, []      => stk
  | stk, i :: is => sExecute st (sStep st stk i) is

def sCompile : AExp → List SInstr
  | .num n     => [.push n]
  | .var x     => [.load x]
  | .plus a b  => sCompile a ++ sCompile b ++ [.plus]
  | .minus a b => sCompile a ++ sCompile b ++ [.minus]
  | .mult a b  => sCompile a ++ sCompile b ++ [.mult]

-- Tests
#eval sExecute (State.update State.empty "X" 3) [] [.push 5, .push 3, .push 1, .minus]
  -- [2, 5]
#eval sCompile (.minus (.var "X") (.mult (.num 2) (.var "Y")))
#eval sExecute (State.update (State.update State.empty "X" 10) "Y" 3) []
  (sCompile (.minus (.var "X") (.mult (.num 2) (.var "Y"))))   -- [4]

/-- Exercise 2.1. Hint: induction on `p1`, generalizing `stk`. -/
theorem sExecute_append (st : State) (p1 p2 : List SInstr) (stk : List Nat) :
    sExecute st stk (p1 ++ p2) = sExecute st (sExecute st stk p1) p2 := by
  sorry

/-- Exercise 2.2. Note the statement is for ANY starting stack `stk`.
Try to see why proving it only for `stk = []` makes the induction hypothesis
too weak. -/
theorem sCompile_correct (st : State) (e : AExp) (stk : List Nat) :
    sExecute st stk (sCompile e) = aeval st e :: stk := by
  sorry

/-- Exercise 2.3. The usual textbook statement. -/
theorem sCompile_correct_empty (st : State) (e : AExp) :
    sExecute st [] (sCompile e) = [aeval st e] := by
  sorry

/-! ### Exercise 2.4 (optional): can compiled code underflow?

A variant of the machine that fails on underflow instead of ignoring it. -/

def binopOpt (f : Nat → Nat → Nat) (stk : List Nat) : Option (List Nat) :=
  match stk with
  | n :: m :: rest => some (f m n :: rest)
  | _              => none

def sStepOpt (st : State) (stk : List Nat) : SInstr → Option (List Nat)
  | .push n => some (n :: stk)
  | .load x => some (st x :: stk)
  | .plus   => binopOpt (· + ·) stk
  | .minus  => binopOpt (· - ·) stk
  | .mult   => binopOpt (· * ·) stk

def sExecuteOpt (st : State) : List Nat → List SInstr → Option (List Nat)
  | stk, []      => some stk
  | stk, i :: is => (sStepOpt st stk i).bind fun stk' => sExecuteOpt st stk' is

theorem sExecuteOpt_append (st : State) (p1 p2 : List SInstr) (stk : List Nat) :
    sExecuteOpt st stk (p1 ++ p2) = (sExecuteOpt st stk p1).bind fun s => sExecuteOpt st s p2 := by
  sorry

theorem sCompile_never_underflows (st : State) (e : AExp) (stk : List Nat) :
    sExecuteOpt st stk (sCompile e) = some (aeval st e :: stk) := by
  sorry

end PSImp
