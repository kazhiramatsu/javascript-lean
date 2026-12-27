import Test262StringGetterRun

/-! A closed Script first declares zero-initialized counters and one
object literal. Its methods may only touch those counters. The final
observation is either a saved call result and associated counter checks
or a throws assertion with optional counter checks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringGetter
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open Objects
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open BoxedMethod.Parser (literal callback)
open StringScripts.Parser (Scope fieldKey member body)

-- Only the scanner's contiguous += token may increment a counter.
-- Whitespace or comments between the two bytes split that token.
def declarations : Nat → Scope → Reader Scope
  | 0,_ => fun _ => none
  | n+1,env => fun ts => do
    if let .word "var" :: .word name :: .gt :: .decimal 0 :: .semi :: rest := ts then
      guard (env.safe name)
      return ← declarations n (env.bind name true) rest
    return (env,ts)

def tick (env : Scope) : Reader (Option String)
  | .word name :: .word "+=" :: .decimal 1 :: .semi :: rest
  | .word name :: .question :: .semi :: rest => do
    guard (env.mutableNames.contains name)
    return (some name,rest)
  | ts => some (none,ts)

def reply (env : Scope) : Reader Reply
  | .word "return" :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (b,rest) ← body env xs
    return (.function b,← blockEnd rest)
  | ts => do
    let (answer,rest) ← StringScripts.Parser.exit ts
    match answer with
    | .raise => return (.raise,rest)
    | .give (.atom (.datum d)) => return (.give d,rest)
    | _ => none

def field (env : Scope) : Reader (Key × Field)
  | .word "get" :: xs => do
    let (k,.lp :: .rp :: .lc :: rest) ← fieldKey xs | none
    let (counter,tail) ← tick env rest
    let (answer,last) ← reply env tail
    return ((k,.getter ⟨counter,answer⟩),last)
  | ts => do
    let (k,xs) ← fieldKey ts
    let (b,rest) ← member env xs
    return ((k,.data b),rest)

def fields (env : Scope) (seen : List Key) : Nat → Reader Fields
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let ((k,f),tail) ← field env ts
    guard (k ≠ StringScripts.matchKey ∧ !seen.contains k)
    match tail with
    | .rc :: .semi :: rest | .comma :: .rc :: .semi :: rest => return ([(k,f)],rest)
    | .comma :: xs =>
      let (more,rest) ← fields env (k :: seen) n xs
      return ((k,f) :: more,rest)
    | _ => none

def application (target : String) : Reader String
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word method :: .dot ::
    .word "call" :: .lp :: .word receiver :: .rp :: rest => do
    guard (receiver = target)
    let _ ← StringForm.library.method method
    return (method,rest)
  | _ => none

def action (env : Scope) (target : String) : Reader (String × Action)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (env.safe name ∧ name ≠ target)
    let (method,.semi :: tail) ← application target xs | none
    return ((method,.assign name),tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word ctor :: .comma :: xs => do
    let mode : Action ← match ctor with
      | "TypeError" => some .typeError
      | "Test262Error" => some .harness
      | _ => none
    let (method,tail) ← application target (← callback xs)
    return ((method,mode),← close none (← blockEnd tail))
  | _ => none

def checks (env : Scope) : Nat → Tokens → Option (List (String × Datum))
  | _,[] => some []
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .comma :: xs => do
    guard (env.values.contains name)
    let (d,tail) ← literal xs
    return (name,d) :: (← checks env n (← close none tail))
  | _,_ => none

def script (ts : Tokens) : Option Program := do
  let (env,.word "var" :: .word localName :: .gt :: .lc :: xs) ←
    declarations ts.length {} ts | none
  guard (env.safe localName)
  let (entries,tail) ← fields env [] 3 xs
  guard (entries.any fun pair => match pair.2 with | .getter _ => true | _ => false)
  let ((method,mode),rest) ← action env localName tail
  let inputs := match mode with | .assign result => env.bind result false | _ => env
  let assertions ← checks inputs rest.length rest
  if let .assign name := mode then
    guard (assertions.any fun pair => pair.1 == name)
  return ⟨⟨env.values.reverse,localName,entries⟩,method,mode,assertions⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  Parser.script (StringForm.kinds false ts)

end JsProof.Test262.StringGetter
