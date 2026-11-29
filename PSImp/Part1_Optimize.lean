import PSImp.Basic

/-!
# Part 1: Optimizing expressions

SF source: Imp, `optimize_0plus`.
-/

namespace PSImp

/-- Rewrite `0 + e` to `e`, everywhere. (Given.) -/
def optimize0plus : AExp → AExp
  | .num n     => .num n
  | .var x     => .var x
  | .plus (.num 0) e2 => optimize0plus e2
  | .plus e1 e2       => .plus (optimize0plus e1) (optimize0plus e2)
  | .minus e1 e2      => .minus (optimize0plus e1) (optimize0plus e2)
  | .mult e1 e2       => .mult (optimize0plus e1) (optimize0plus e2)

#eval optimize0plus (.plus (.num 0) (.plus (.num 0) (.var "x")))   -- var "x"
#eval optimize0plus (.mult (.plus (.num 0) (.num 2)) (.num 3))

/-- Exercise 1.1.
Hint: induction on `a`. In the `plus` case, `optimize0plus` matches on its left
argument, so case-split on it (and on the number inside `num`), or use
functional induction (`optimize0plus.induct`). -/
theorem optimize0plus_sound (st : State) (a : AExp) :
    aeval st (optimize0plus a) = aeval st a := by
  sorry

/-- Exercise 1.2. Apply `optimize0plus` to every arithmetic subexpression of a
boolean expression (and recurse through `not` and `and`). -/
def optimizeBexp : BExp → BExp := sorry

theorem optimizeBexp_sound (st : State) (b : BExp) :
    beval st (optimizeBexp b) = beval st b := by
  sorry

/-- Exercise 1.3. A stronger optimizer. It should handle
`e + 0`, `e - 0`, `1 * e`, `e * 1`, `0 * e`, `e * 0` (and `0 + e`).
Challenge: make `(0 + 0) + e` and `(1 * 1) * e` simplify in a single pass. -/
def optimizeAexp : AExp → AExp := sorry

theorem optimizeAexp_sound (st : State) (a : AExp) :
    aeval st (optimizeAexp a) = aeval st a := by
  sorry

/-- Exercise 1.4. The rewrite `(a - b) + b ⟶ a` looks plausible but is UNSOUND
here. Exhibit a state and expressions that witness this, then explain in a comment
(one sentence) why truncated subtraction breaks it. -/
theorem minus_plus_unsound :
    ∃ (st : State) (a b : AExp),
      aeval st (.plus (.minus a b) b) ≠ aeval st a := by
  sorry

end PSImp
