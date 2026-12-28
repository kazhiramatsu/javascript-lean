import Test262RegExpSplitSpeciesTerms

/-! Optional mutations each precede a single call. Neither a failed
unasserted call nor an exception in a write can satisfy assert.throws. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSplitSpecies.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpMatchError.Parser (expect)
open RegExpItems.Parser (goal)
open RegExpParts.Parser (goals)
open BigIntMethod.Parser (blockEnd close)

def operation (n : Names) (op : Option Input) : Reader Row
  | .word "assert" :: xs => do
    let (b,xs) ← expect (.word "assert" :: xs)
    let (arg,xs) ← invoke n xs
    return (⟨op,arg,.failure b⟩,← close none (← blockEnd xs))
  | .word out :: .gt :: xs => do
    guard (n.result = some out)
    let (arg,.semi :: ys) ← invoke n xs | none
    let (g,ys) ← goal out ys
    let (gs,tail) ← goals out ys.length ys
    return (⟨op,arg,.array (g :: gs)⟩,tail)
  | xs => do
    let (arg,.semi :: tail) ← invoke n xs | none
    return (⟨op,arg,.ignore⟩,tail)

def row (n : Names) (xs : Tokens) : Option (Row × Tokens) :=
  match write n xs with
  | none => operation n none xs
  | some (op,ys) => operation n (some op) ys

def rows (n : Names) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,xs => do
    let (r,tail) ← row n xs
    return r :: (← rows n k tail)
  | _,_ => none

end JsProof.Test262.RegExpSplitSpecies.Parser
