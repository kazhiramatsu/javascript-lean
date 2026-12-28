import Test262RegExpArgumentsTerms

/-! The first assert rules out undefined. Remaining reads use the
length property or a concrete integer key, and a literal expectation.
No extra script statements are discarded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpArguments
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open Values (Datum)
open BigIntMethod.Parser (close)
open RegExpCallback.Parser (call)

def assigned (name : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp :: .word lhs :: .comma ::
      .word "undefined" :: tail => do
    guard (name = lhs)
    close none tail
  | _ => none

def key : Reader Key
  | .dot :: .word "length" :: xs => some (Assign.lengthKey,xs)
  | .lb :: .decimal n :: .rb :: xs => do
    guard (n < Arrays.maxLength)
    return (Assign.indexKey n,xs)
  | _ => none

def readPost (name : String) : Nat → Tokens → Option (List (Key × Datum))
  | _,[] => some []
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word base :: xs => do
    guard (base = name)
    let (k,.comma :: rest) ← key xs | none
    let (d,tail) ← BoxedMethod.Parser.literal rest
    return (k,d) :: (← readPost name n (← close none tail))
  | _,_ => none

def scriptBody (ts : Tokens) : Option Program := do
  let (n,ts) ← before "arguments" ts
  guard (n.init = .undef)
  let (bound,ts) ← matcher n ts
  let ((.inline pat,s),.semi :: tail) ← call bound n.fn ts | none
  let rest ← assigned n.output tail
  let wants ← readPost n.output rest.length rest
  guard (!wants.isEmpty)
  return ⟨n.output,pat,bound.isSome,s,wants⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.scriptBody (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpArguments
