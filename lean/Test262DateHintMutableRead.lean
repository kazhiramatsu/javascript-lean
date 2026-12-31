import Test262DateHintMutableScan

/-! The three phases have fixed, non-overlapping bindings. No command
can access a future local or redefine an intrinsic name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)

def capture : Tokens → Option Tokens
  | .word "var" :: .word "toPrimitive" :: .gt :: .word "Date" :: .dot :: .word "prototype" ::
    .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: .semi :: ts => some ts
  | _ => none

def borrowed (phase : Phase) : Nat → Tokens → Option (List Command × Tokens)
  | _,.word "var" :: ts => some ([],ts)
  | fuel+1,ts => do
    let (cmd,rest) ← assertion phase ts
    let (tail,last) ← borrowed phase fuel rest
    return (cmd::tail,last)
  | _,_ => none

def member (name : String) : Tokens → Option (Datum × Tokens)
  | .word k :: .lp :: .rp :: .lc :: .word "return" :: ts => do
    guard (k == name)
    let (v,.semi :: .rc :: rest) ← atom ts | none
    return (v,rest)
  | _ => none

def objectLiteral : Tokens → Option (Datum × Datum × Tokens)
  | .word "obj" :: .gt :: .lc :: ts => do
    let (a,.comma :: rest) ← member "toString" ts | none
    let (b,.rc :: .semi :: rest) ← member "valueOf" rest | none
    return (a,b,rest)
  | _ => none

def dateDeclaration : Tokens → Option Tokens
  | .word "dateobj" :: .gt :: .word "new" :: .word "Date" :: .lp :: .rp :: .semi :: ts =>
      some ts
  | _ => none

def commands : Nat → Tokens → Option (List Command × Text × Tokens)
  | _, .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "toPrimitive" :: .dot :: .word "name" :: .comma :: .text n ::
      .rp :: .semi :: ts => some ([],n,ts)
  | fuel+1,ts => do
    let (cmd,rest) ← action ts
    let (tail,n,last) ← commands fuel rest
    return (cmd::tail,n,last)
  | _,_ => none

def descriptor : Tokens → Option Tokens
  | .word "var" :: .word "desc" :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word "Date" :: .dot :: .word "prototype" ::
    .comma :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rp :: .semi :: rest => some rest
  | _ => none

def expectFlag (name : String) : Tokens → Option (Bool × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "desc" :: .dot :: .word k ::
    .comma :: .word b :: .rp :: .semi :: rest => do
    guard (k == name)
    return (← bool b,rest)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (noBreak ts)
  let tokens ← capture (ts.map Lex.Token.kind)
  let (before,rest) ← borrowed .early 24 tokens
  let (text,value,rest) ← objectLiteral rest
  let (calls,rest) ← borrowed .borrowed 24 rest
  let rest ← dateDeclaration rest
  let (direct,n,rest) ← commands 48 rest
  let rest ← descriptor rest
  let (c,rest) ← expectFlag "configurable" rest
  let (e,rest) ← expectFlag "enumerable" rest
  let (w,[]) ← expectFlag "writable" rest | none
  guard (!before.isEmpty && !calls.isEmpty && !direct.isEmpty)
  return ⟨before,text,value,calls,direct,⟨n,c,e,w⟩⟩

end JsProof.Test262.DateHintMutable
