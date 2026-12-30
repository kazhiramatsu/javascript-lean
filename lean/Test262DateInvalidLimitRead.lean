import Test262DateInvalidLimitLoop
import Test262DateInvalidISORead
import Test262RegExpPastEndScan

/-! Parse the closed helper, each actual comparison, the array and
the entire loop. Only primitive numeric expressions and a bounded
index diagnostic string are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidLimit
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateInvalidISO (Active Clock Invalidated Observed realm initial ready allowed)
set_option exponentiation.threshold 4096

abbrev lexAll := RegExpPastEndScan.lexAll
abbrev Tokens := List Lex.Kind
open DateInvalidISO (input unsigned)

structure Program where
  base : Number
  tests : List Comparison
  entries : List Entry
  claims : Claims
  deriving Lean.ToExpr

def helper : Tokens → Option (Number × Tokens)
  | .word "function" :: .word "addToLimit" :: .lp :: .word "n" :: .rp ::
    .lc :: .word "return" :: base :: .sign false :: .word "n" :: .semi :: .rc ::
    rest => do return (← unsigned base,rest)
  | _ => none

def tests : Nat → Tokens → Option (List Comparison × Tokens)
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: fixed ::
      .equal true false :: .word "addToLimit" :: .lp :: rest => do
    let (delta,.rp :: .comma :: .word expected :: .rp :: .semi :: tail) ← input rest | none
    guard (expected == "true" || expected == "false")
    let (qs,last) ← tests n tail
    return (⟨← unsigned fixed,delta,expected == "true"⟩ :: qs,last)
  | _,.word "var" :: .word "times" :: .gt :: .lb :: rest => some ([],rest)
  | _,_ => none

def term : Tokens → Option (Term × Tokens)
  | .word "Number" :: .dot :: .word "MAX_VALUE" :: ts => some (.maximum,ts)
  | .word "Infinity" :: ts => some (.infinity,ts)
  | .word "addToLimit" :: .lp :: ts => do
    let (d,.rp :: tail) ← input ts | none
    return (.add d,tail)
  | _ => none

def entry : Tokens → Option (Entry × Tokens)
  | .sign true :: ts => do
    let (t,rest) ← term ts
    return (⟨true,t⟩,rest)
  | ts => do
    let (t,rest) ← term ts
    return (⟨false,t⟩,rest)

def array : Nat → Tokens → Option (List Entry × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← entry ts
    match rest with
    | .comma :: tail =>
      let (xs,last) ← array n tail
      return (x::xs,last)
    | .rb :: .semi :: last => return ([x],last)
    | _ => none

def header : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "var" :: .word "i" :: .gt :: .decimal 0 ::
    .comma :: .word "len" :: .gt :: .word "times" :: .dot :: .word "length" :: .semi ::
    .word "i" :: .word "<" :: .word "len" :: .semi :: .word "i" :: .word "++" ::
    .rp :: .lc :: .word "var" :: .word "d" :: .gt :: .word "new" :: .word "Date" ::
    .lp :: .rp :: .semi :: rest => some rest
  | _ => none

def suffix : Tokens → Option Tokens
  | .comma :: .text left :: .sign false :: .word "i" :: .sign false :: .text right ::
      .rp :: .semi :: tail => do
    guard (left == GeneratorMeta.ascii "times[" && right == GeneratorMeta.ascii "]")
    return tail
  | .rp :: .semi :: tail => some tail
  | _ => none

def mutation : Tokens → Option (Number × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "d" :: .dot ::
    .word "setTime" :: .lp :: .word "times" :: .lb :: .word "i" :: .rb ::
    .rp :: .comma :: ts => do
      let (n,rest) ← input ts
      return (n,← suffix rest)
  | _ => none

def observation (method : String) : Tokens → Option (Number × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "d" :: .dot ::
    .word name :: .lp :: .rp :: .comma :: ts => do
      guard (name == method)
      let (n,.rp :: .semi :: rest) ← input ts | none
      return (n,rest)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpPastEndScan.allowed ts)
  let (base,rest) ← helper (ts.map Lex.Token.kind)
  let (qs,beginArray) ← tests 12 rest
  guard (!qs.isEmpty)
  let (xs,last) ← array 16 beginArray
  let (stored,reading) ← mutation (← header last)
  let (observed,v) ← observation "getTime" reading
  let (value,[.rc]) ← observation "valueOf" v | none
  return ⟨base,qs,xs,⟨stored,observed,value⟩⟩

end JsProof.Test262.DateInvalidLimit
