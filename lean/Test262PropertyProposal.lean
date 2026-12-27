import Test262PropertyEscapes

/-!
Untrusted numeric proposals for the two array shapes. Only literals
from the input file are used as the source of a certificate. Punctuation,
width, case and the grouping into ordered pairs are checked separately
by the spelling proof.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PropertyEscapes

private def number (s : String) :=
  (s.toList.take 6).foldl (fun n c =>
    n*16 + (if c ≤ '9' then c.toNat - 48 else c.toNat - 55)) 0

def singles (s : String) := (s.splitOn "0x").tail.map number

private def pair : List Nat → List (Nat × Nat)
  | a :: b :: tail => (a,b) :: pair tail
  | _ => []

def ranges (s : String) := pair (singles s)

end JsProof.Test262.PropertyEscapes
