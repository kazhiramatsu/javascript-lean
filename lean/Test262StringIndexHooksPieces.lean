import Test262StringIndexHooksRead

/-! Independent kernel reductions, joined by a structural equality
for every list of tests. The last block is unbounded. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringIndexHooks

def firstThree : List Test → List Test
  | a::b::c::_ => [a,b,c]
  | xs => xs

def later : List Test → List Test
  | _::_::_::rest => rest
  | _ => []

theorem join (xs : List Test) (a : allPassed (firstThree xs) = true)
    (b : allPassed (later xs) = true) : allPassed xs = true := by
  match xs with
  | [] | [_] | [_,_] => exact a
  | _::_::_::_ =>
    simp only [firstThree,allPassed,Bool.and_eq_true] at a
    simp only [allPassed,Bool.and_eq_true]
    exact ⟨a.1,a.2.1,a.2.2.1,b⟩

def chunk (p : Program) : Nat → List Test
  | 0 => p.tests
  | i+1 => later (chunk p i)

def ready (p : Program) := !p.tests.isEmpty && decide (p.names.poison ≠ p.names.custom)

theorem checked {p : Program} (ok : ready p = true)
    (part0 : allPassed (firstThree (chunk p 0)) = true)
    (part1 : allPassed (firstThree (chunk p 1)) = true)
    (part2 : allPassed (firstThree (chunk p 2)) = true)
    (part3 : allPassed (firstThree (chunk p 3)) = true)
    (part4 : allPassed (firstThree (chunk p 4)) = true)
    (part5 : allPassed (firstThree (chunk p 5)) = true)
    (part6 : allPassed (firstThree (chunk p 6)) = true)
    (part7 : allPassed (firstThree (chunk p 7)) = true)
    (done : allPassed (chunk p 8) = true) : check p = true := by
  have rest7 := join (chunk p 7) part7 done
  have rest6 := join (chunk p 6) part6 rest7
  have rest5 := join (chunk p 5) part5 rest6
  have rest4 := join (chunk p 4) part4 rest5
  have rest3 := join (chunk p 3) part3 rest4
  have rest2 := join (chunk p 2) part2 rest3
  have rest1 := join (chunk p 1) part1 rest2
  have rest0 := join (chunk p 0) part0 rest1
  exact (Bool.and_eq_true ..).mpr ⟨ok,rest0⟩

end JsProof.Test262.StringIndexHooks
