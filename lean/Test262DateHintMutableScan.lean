import Test262DateHintMutableProgram
import Test262StringLiteralScan

/-! Restricted lexical grammar. Capture, plain-object and Date variables
are distinct and fixed. The input controls hints, expectations, method
bodies and writes. Preserve every restricted line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

def noBreak : Lex.Tokens → Bool
  | [] => true
  | ⟨.word "=>",_,true⟩ :: _ => false
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _::ts => noBreak ts

def bool : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def atom : Tokens → Option (Datum × Tokens)
  | .text t :: ts => some (.text t,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | .decimal n :: ts => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),ts)
  | _ => none

def hint : Tokens → Option (Hint × Tokens)
  | .rp :: ts => some (.missing,ts)
  | .lb :: .text x :: .rb :: .rp :: ts => some (.wrapped x,ts)
  | .lc :: .word "toString" :: .lp :: .rp :: .lc :: .word "throw" ::
    .text x :: .semi :: .rc :: .rc :: .rp :: ts => some (.hostile x,ts)
  | ts => do
    let (x,.rp::rest) ← atom ts | none
    return (.atom x,rest)

def maybeHint : Tokens → Option (Hint × Tokens)
  | .rp :: ts => some (.missing,ts)
  | .comma :: ts => hint ts
  | _ => none

def callArgs (object : Bool) : Tokens → Option (Site × Hint × Tokens)
  | .word "toPrimitive" :: .dot :: .word "call" :: .lp :: ts => do
    let (self,ts) ← if object then
        match ts with
        | .word "obj" :: rest => some (none,rest)
        | _ => none
      else do
        let (x,rest) ← atom ts
        pure (some x,rest)
    let (arg,rest) ← maybeHint ts
    return (.borrowed self,arg,rest)
  | _ => none

def nativeCall : Tokens → Option (Site × Hint × Tokens)
  | .word "dateobj" :: .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: .lp :: ts =>
    do return (.direct,← hint ts)
  | _ => none

inductive Phase where
  | early | borrowed | direct

def expression : Phase → Tokens → Option (Site × Hint × Tokens)
  | .early => callArgs false
  | .borrowed => callArgs true
  | .direct => nativeCall

def assertion (phase : Phase) : Tokens → Option (Command × Tokens)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .lp :: .rp :: .word "=>" :: ts => do
    let (site,arg,.rp :: .semi :: rest) ← expression phase ts | none
    return (.call ⟨site,arg,none⟩,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (site,arg,.comma :: rest) ← expression phase ts | none
    let (v,.rp :: .semi :: tail) ← atom rest | none
    return (.call ⟨site,arg,some v⟩,tail)
  | _ => none

def rhs : Tokens → Option (Rhs × Tokens)
  | .lc :: .rc :: .semi :: ts => some (.empty,ts)
  | .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (checked,ts) := match ts with
      | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "this" ::
          .comma :: .word "dateobj" :: .rp :: .semi :: rest => (true,rest)
      | _ => (false,ts)
    let .word "return" :: rest := ts | none
    let (x,.semi :: .rc :: .semi :: tail) ← atom rest | none
    return (.method checked x,tail)
  | ts => do
    let (x,.semi :: rest) ← atom ts | none
    return (.constant x,rest)

def action : Tokens → Option (Command × Tokens)
  | .word "Date" :: .dot :: .word "prototype" :: .dot :: .word k :: .gt :: ts => do
    guard (k == "toString" || k == "valueOf")
    let (v,rest) ← rhs ts
    return (.write (k == "toString") v,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "dateobj" ::
    .equal false false :: .decimal n :: .comma :: .word result :: .rp :: .semi :: ts => do
    guard (n ≤ 9007199254740991)
    return (.equal (.ofNat n) (← bool result),ts)
  | ts => assertion .direct ts

end JsProof.Test262.DateHintMutable
