import Test262RegExpProtocolTerms

/-! Scripts use the same operation in every assertion. Every successful
parse consumes the entire body, including optional assertion messages. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpProtocol.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def error : String → Option Bool
  | "Test262Error" => some true
  | "TypeError" => some false
  | _ => none

def assertion (name : String) : Reader Expected := fun ts => do
  let (d,tail) ← BoxedMethod.Parser.literal ts
  let rest ← close none tail
  match name,d with
  | "sameValue",_ => return (.same d,rest)
  | "notSameValue",.null => return (.nonNull,rest)
  | _,_ => none

def row (k : Kind) (ref : Option String) : Reader Row
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((t,v),tail) ← application k ref xs
    return (⟨t,v,.failure (← error name)⟩,← close none (← blockEnd tail))
  | .word "assert" :: .dot :: .word name :: .lp :: xs => do
    let ((t,v),.comma :: tail) ← application k ref xs | none
    let (want,rest) ← assertion name tail
    return (⟨t,v,want⟩,rest)
  | _ => none

def more (k : Kind) (ref : Option String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | fuel+1,ts => do
    let (r,tail) ← row k ref ts
    return r :: (← more k ref fuel tail)
  | _,_ => none

def read (k : Kind) (ts : Tokens) : Option Program := do
  let ((name,fs),xs) ← declaration ts
  let (x,tail) ← row k name xs
  return ⟨fs,x :: (← more k name tail.length tail)⟩

end JsProof.Test262.RegExpProtocol.Parser
