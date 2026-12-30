import Test262StringRawAssignRun
import Test262RegExpUnicodeScan

/-! Exactly one var target initialized with an empty array. Keys
in an ordinary bag are data property keys. A misspelled length is
an unrelated property, not a spelling accepted for length. Omitted
template arguments supply undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

namespace JsProof.Test262.StringRawAssign
open Objects
open StringScripts (World)
open Objects.StringRaw (rawKey)
open TypedArrayBrands (Reader Tokens)
open JsProof.Test262.StringRaw (Bag Entries Call)
open StringCalls (Input)
open StringCalls.Parser (datum)
open StringCodes (endAssert)

def dataKey : Reader Key
  | .word k :: rest => do
    guard (identifier k && k != "__proto__")
    return (PrimitiveHome.key k,rest)
  | ts => JsProof.Test262.StringRaw.Parser.fieldKey ts

def entries (seen : List Key) : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc :: rest := ts then return ([],rest)
    let (k,.colon :: tail) ← dataKey ts | none
    guard (!seen.contains k)
    let (d,more) ← BoxedMethod.Parser.literal tail
    let p := (k, Input.plain (datum d))
    match more with
    | .rc :: rest => return ([p],rest)
    | .comma :: rest =>
      let (ps,last) ← entries (k :: seen) n rest
      return (p :: ps,last)
    | _ => none

def plain : Input → Bool
  | .plain (.simple (.atom (.datum _))) => true
  | _ => false

def value : Reader Bag
  | .lc :: rest => do
    let (xs,tail) ← entries [] 32 rest
    return (.fields xs,tail)
  | .lb :: rest => do
    let (xs,tail) ← JsProof.Test262.StringRaw.Parser.array {} 32 rest
    guard (xs.all plain)
    return (.array xs,tail)
  | _ => none

def invoke (target : Option String) : Reader Call
  | .word "String" :: .dot :: .word "raw" :: .lp :: .rp :: tail =>
    some (⟨.direct (.plain (datum .undef)),[]⟩,tail)
  | .word "String" :: .dot :: .word "raw" :: .lp :: .word x :: rest => do
    guard (target = some x)
    let recv := JsProof.Test262.StringRaw.Template.direct (.plain (.name x))
    match rest with
    | .rp :: tail => return (⟨recv,[]⟩,tail)
    | .comma :: tail =>
      let (xs,last) ← StringCodes.params {} 32 tail
      guard (xs.all plain)
      return (⟨recv,xs⟩,last)
    | _ => none
  | _ => none

def assertion (target : Option String) : Reader Action
  | .word "sameValue" :: .lp :: .word "String" :: .dot :: .word "raw" :: .dot ::
      .word "length" :: .comma :: ts => do
    let (d,tail) ← BoxedMethod.Parser.literal ts
    return (.arity d,← endAssert tail)
  | .word "sameValue" :: .lp :: ts => do
    let (c,.comma :: .text s :: tail) ← invoke target ts | none
    return (.expect c (.text s),← endAssert tail)
  | .word "throws" :: .lp :: .word err :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: ts => do
    let (c,.semi :: .rc :: tail) ← invoke target ts | none
    return (.expect c (← StringCodes.exception err),← endAssert tail)
  | _ => none

def many (target : Option String) : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,.word "var" :: .word x :: .gt :: .lb :: .rb :: .semi :: tail => do
    guard (target.isNone && Realm.scriptIdentifier x)
    return .start x :: (← many (some x) n tail)
  | n+1,.word "assert" :: .dot :: ts => do
    let (a,rest) ← assertion target ts
    return a :: (← many target n rest)
  | n+1,.word x :: .dot :: .word "raw" :: .gt :: ts => do
    guard (target = some x)
    let (b,.semi :: tail) ← value ts | none
    return .update x b :: (← many target n tail)
  | _,_ => none

abbrev lexAll := RegExpUnicodeScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← many none 64 (ts.map Lex.Token.kind)
  guard (p.any (fun a => match a with | .update .. => true | _ => false))
  guard (p.any (fun a => match a with | .expect .. => true | _ => false))
  return p

end JsProof.Test262.StringRawAssign
