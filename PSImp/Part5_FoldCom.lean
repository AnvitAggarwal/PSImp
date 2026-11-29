import PSImp.Part1_Optimize
import PSImp.Part4_Equiv

/-!
# Part 5: Constant folding for programs

SF source: Equiv, `fold_constants_*`.

You may use sorry'd lemmas from Part 4 here.
-/

namespace PSImp

/-- Evaluate constant subexpressions at "compile time". (Given.) -/
def foldConstantsA : AExp → AExp
  | .num n => .num n
  | .var x => .var x
  | .plus a b =>
    match foldConstantsA a, foldConstantsA b with
    | .num n1, .num n2 => .num (n1 + n2)
    | a', b'           => .plus a' b'
  | .minus a b =>
    match foldConstantsA a, foldConstantsA b with
    | .num n1, .num n2 => .num (n1 - n2)
    | a', b'           => .minus a' b'
  | .mult a b =>
    match foldConstantsA a, foldConstantsA b with
    | .num n1, .num n2 => .num (n1 * n2)
    | a', b'           => .mult a' b'

def foldConstantsB : BExp → BExp
  | .tt => .tt
  | .ff => .ff
  | .eq a b =>
    match foldConstantsA a, foldConstantsA b with
    | .num n1, .num n2 => if n1 = n2 then BExp.tt else BExp.ff
    | a', b'           => .eq a' b'
  | .le a b =>
    match foldConstantsA a, foldConstantsA b with
    | .num n1, .num n2 => if n1 ≤ n2 then BExp.tt else BExp.ff
    | a', b'           => .le a' b'
  | .not b =>
    match foldConstantsB b with
    | .tt => .ff
    | .ff => .tt
    | b'  => .not b'
  | .and a b =>
    match foldConstantsB a, foldConstantsB b with
    | .tt, b' => b'
    | .ff, _  => .ff
    | a', .tt => a'
    | _, .ff  => .ff
    | a', b'  => .and a' b'

def foldConstantsC : Com → Com
  | .skip       => .skip
  | .assign x a => .assign x (foldConstantsA a)
  | .seq c1 c2  => .seq (foldConstantsC c1) (foldConstantsC c2)
  | .ifte b c1 c2 =>
    match foldConstantsB b with
    | .tt => foldConstantsC c1
    | .ff => foldConstantsC c2
    | b'  => .ifte b' (foldConstantsC c1) (foldConstantsC c2)
  | .loop b c =>
    match foldConstantsB b with
    | .ff => .skip
    | b'  => .loop b' (foldConstantsC c)

#eval foldConstantsA (.minus (.var "x") (.plus (.num 1) (.mult (.num 2) (.num 3))))
#eval foldConstantsC
  (.seq (.assign "x" (.plus (.num 2) (.num 3)))
        (.ifte (.le (.num 1) (.num 2)) (.assign "y" (.num 1)) (.assign "y" (.num 2))))

/-- Exercise 5.1 -/
theorem foldConstantsA_sound (a : AExp) : AEquiv a (foldConstantsA a) := by
  sorry

/-- Exercise 5.2 -/
theorem foldConstantsB_sound (b : BExp) : BEquiv b (foldConstantsB b) := by
  sorry

/-- Exercise 5.3. Hint: use the congruence lemmas from Part 4
(`seq_congr`, `ifte_congr`, `loop_congr`, `assign_congr`) and `CEquiv.trans`.
The `ifte`/`loop` cases split on the result of `foldConstantsB` (use `split`
or `rcases h : foldConstantsB b with _ | _ | ...`). -/
theorem foldConstantsC_sound (c : Com) : CEquiv c (foldConstantsC c) := by
  sorry

/-! ## Exercise 5.4: combine with Part 1 -/

/-- Apply `optimize0plus` to every arithmetic expression inside a command and
`optimizeBexp` to every condition. -/
def optimize0plusC : Com → Com := sorry

theorem optimize0plusC_sound (c : Com) : CEquiv c (optimize0plusC c) := by
  sorry

def optimizeC (c : Com) : Com := optimize0plusC (foldConstantsC c)

theorem optimizeC_sound (c : Com) : CEquiv c (optimizeC c) := by
  sorry

/-! ## Exercise 5.5 (open-ended)

Write `simplifySkips : Com → Com` that removes `skip` from sequences
(`skip; c` and `c; skip`), and prove it sound. -/

def simplifySkips : Com → Com := sorry

theorem simplifySkips_sound (c : Com) : CEquiv c (simplifySkips c) := by
  sorry
end PSImp
