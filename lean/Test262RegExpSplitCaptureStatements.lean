import Test262RegExpSplitCaptureTerms

/-! One flags assignment, one borrowed call and trailing observations.
The constructor argument object and the output array have separate
bindings and are read independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSplitCapture.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpSplitBorrow.Parser (species request)
open BigIntMethod.Parser (close)

def same (ref : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: tail =>
    if id = ref then some tail else none
  | _ => none

def observations (base : String) : Sink → Reader Expected
  | .flags ref,xs => do
    let .comma :: .text flags :: tail ← same ref xs | none
    return (.flags flags,← close none tail)
  | .pair self args,.word "assert" :: .lp :: .word name :: .word "instanceof" :: xs => do
    guard (name = self)
    let xs ← close none (← species base xs)
    let .dot :: .word "length" :: .comma :: xs ← same args xs | none
    let (size,xs) ← BoxedMethod.Parser.literal xs
    let .lb :: .decimal 0 :: .rb :: .comma :: .word obj :: xs ← same args (← close none xs) | none
    guard (obj = base)
    let .lb :: .decimal 1 :: .rb :: .comma :: .text flags :: xs ← same args (← close none xs) | none
    return (.pair size flags,← close none xs)
  | _,_ => none

def update (base : String) : Reader (Option Values.Text)
  | .word id :: .dot :: .word "flags" :: .gt :: .text text :: .semi :: xs =>
    if id = base then some (some text,xs) else none
  | xs => some (none,xs)

def row (base : String) (sink : Sink) (result : Option String) (xs : Tokens) : Option (Row × Tokens) := do
  let (flags,xs) ← update base xs
  let (call,xs) ← request base result xs
  match call.expected with
  | .failure _ => none
  | _ =>
    let (expected,tail) ← observations base sink xs
    return (⟨flags,call,expected⟩,tail)

def rows (base : String) (sink : Sink) (result : Option String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,xs => do
    let (r,tail) ← row base sink result xs
    return r :: (← rows base sink result k tail)
  | _,_ => none

end JsProof.Test262.RegExpSplitCapture.Parser
