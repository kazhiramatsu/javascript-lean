import Test262RegExpSplitBorrow
import Test262RegExpMatchErrorTerms

/-! A borrowed split expression, an assignment with array assertions
or a failure assertion. Only assertions on this result variable are
consumed. Additional observations can follow in the caller. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpSplitBorrow.Parser
open TypedArrayBrands (Tokens Reader)
open Values (Datum)
open RegExpProtocol.Parser (computed)
open RegExpMatchError.Parser (expect)
open BigIntMethod.Parser (close blockEnd)
open RegExpItems (Goal)
open RegExpItems.Parser (goal)

def fixed := ["Number","Date","assert"] ++ RegExpParts.Parser.fixed

def species (base : String) : Tokens → Option Tokens
  | .word name :: .dot :: .word "constructor" :: .lb :: .word "Symbol" :: .dot ::
      .word "species" :: .rb :: xs => if name = base then some xs else none
  | _ => none

def assigned (base : String) (ts : Tokens) : Option Tokens := do
  let .gt :: .word "function" :: .lp :: xs ← species base ts | none
  return xs

def args : Reader (Datum × Datum)
  | .rp :: xs => some ((.undef,.undef),xs)
  | .comma :: ts => do
    let (d,xs) ← BoxedMethod.Parser.literal ts
    match xs with
    | .rp :: tail => return ((d,.undef),tail)
    | .comma :: ys =>
      let (limit,.rp :: tail) ← BoxedMethod.Parser.literal ys | none
      return ((d,limit),tail)
    | _ => none
  | _ => none

def invoke (base : String) : Reader (Datum × Datum)
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let .dot :: .word "call" :: .lp :: .word name :: tail ← computed .split xs | none
    guard (base = name)
    args tail
  | _ => none

def goals (out : String) : Nat → Reader (List Goal)
  | k+1,xs => do
    if let some (g,tail) := goal out xs then
      let (gs,rest) ← goals out k tail
      return (g :: gs,rest)
    return ([],xs)
  | 0,xs => some ([],xs)

def request (base : String) (result : Option String) : Reader Request
  | .word "assert" :: xs => do
    let (b,xs) ← expect (.word "assert" :: xs)
    let ((arg,lim),xs) ← invoke base xs
    return (⟨arg,lim,.failure b⟩,← close none (← blockEnd xs))
  | .word out :: .gt :: xs => do
    guard (result = some out)
    let ((arg,lim),.semi :: ys) ← invoke base xs | none
    let (g,ys) ← goal out ys
    let (gs,rest) ← goals out ys.length ys
    return (⟨arg,lim,.array (g :: gs)⟩,rest)
  | xs => do
    let ((arg,lim),.semi :: tail) ← invoke base xs | none
    return (⟨arg,lim,.ignore⟩,tail)

end JsProof.Test262.RegExpSplitBorrow.Parser
