import Test262JSONRawRoundTripRun

/-! Closed Script reader for two noncapturing arrows with independent
parameters. Every binding occurrence, BigInt operand, comparison and
destructuring position is checked before reducing to Program. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONRawRoundTrip
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open GeneratorMeta (ascii)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    if digit c then
      let (tokens,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line tokens (← scan n false rest)
    if c == '%' || c == '?' then
      guard (!cs.head?.any (fun d => d == '=' || d == '?' || d == '.'))
      let name := if c == '%' then "#rem" else "#choose"
      return ⟨.word name,line⟩ :: (← scan n false cs)
    let (part,rest) ← NumberRange.piece line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "jsonRawRoundTrip" "unsupported round-trip token"

def input : Reader (String × Int)
  | .word "const" :: .word name :: .eq :: ts => do
    guard (name != "__proto__")
    let .word "#big" :: .number n :: .semi :: ts ←
      consume [.word "BigInt",.lp,.word "Number",.dot,.word "MAX_SAFE_INTEGER",.rp,.plus] ts | none
    return ((name,n),ts)
  | _ => none

def reviver : Reader String
  | .word "const" :: .word fn :: .eq :: .lp :: .word k :: .comma :: .word v :: ts => do
    guard (BoundInvocation.distinct [k,v,"source"])
    let ts ← consume [.comma,.lc,.word "source",.rc,.rp,.arrow,.word "typeof",.word v,
      .same,.str (ascii "number"),.both,.word v,.word "#rem",.number 1,.same,.number 0] ts
    return (fn,← consume [.word "#choose",.word "BigInt",.lp,.word "source",.rp,
      .colon,.word v,.semi] ts)
  | _ => none

def recoveredTest (name rev : String) : Reader String
  | .word "const" :: .word result :: .eq :: ts => do
    let ts ← consume [.word "JSON",.dot,.word "parse",.lp,.word "String",.lp,.word name,
      .rp,.comma,.word rev,.rp,.semi] ts
    let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word result,.comma,.word name] ts
    return (result,← finish ts)
  | _ => none

def replacer : Reader String
  | .word "const" :: .word fn :: .eq :: .lp :: .word k :: .comma :: .word v :: ts => do
    guard (BoundInvocation.distinct [k,v])
    let ts ← consume [.rp,.arrow,.word "typeof",.word v,.same,.str (ascii "bigint"),
      .word "#choose",.word "JSON",.dot,.word "rawJSON",.lp,.word v,.rp,.colon,.word v,.semi] ts
    return (fn,ts)
  | _ => none

def parse (tokens : Tokens) : Option Program := do
  let ((name,delta),ts) ← input (← JSONRaw.separated tokens)
  let (decode,ts) ← reviver ts
  let (restored,ts) ← recoveredTest name decode ts
  let (encode,.word "const" :: .word output :: .eq :: ts) ← replacer ts | none
  guard (BoundInvocation.distinct [name,decode,restored,encode,output])
  let ts ← consume [.word "JSON",.dot,.word "stringify",.lp,.lc,.word name,.rc,.comma,
    .word encode,.rp,.semi] ts
  let .str expected :: ts ← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word output,.comma] ts | none
  guard (← finish ts).isEmpty
  return ⟨name,delta,expected⟩

end JsProof.Test262.JSONRawRoundTrip
