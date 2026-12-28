import Test262ReflectExtensibleRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectExtensible
open DescriptorScripts.Parser (Reader Tokens)
open ReflectData (nameOK finish)
abbrev lexAll := SearchScripts.lexAll
abbrev intact := DescriptorScripts.contiguous

def flag : Reader Bool
  | .word "true" :: rest => some (true,rest)
  | .word "false" :: rest => some (false,rest)
  | _ => none

def parameter : Reader (Option String)
  | .rp :: .lc :: rest => some (none,rest)
  | .word name :: .rp :: .lc :: rest => do
    guard (nameOK name)
    return (some name,rest)
  | _ => none

def action (param : Option String) : Reader Bool
  | .word "Object" :: .dot :: .word "preventExtensions" :: .lp :: .word x :: .rp :: .semi :: ts => do
    guard (param == some x)
    return (true,ts)
  | ts => some (false,ts)

def declaration (x : String) : Reader Statement
  | .lc :: .rc :: .semi :: rest => some (.declare x none,rest)
  | .word "new" :: .word "Proxy" :: .lp :: .lc :: .rc :: .comma :: .lc ::
    .word "preventExtensions" :: .colon :: .word "function" :: .lp :: ts => do
    let (p,tail) ← parameter ts
    let (lock,.word "return" :: more) ← action p tail | none
    let (b,.semi :: .rc :: .rc :: .rp :: .semi :: last) ← flag more | none
    return (.declare x (some ⟨lock,b⟩),last)
  | _ => none

def same : Reader Statement
  | .word "Reflect" :: .dot :: .word "preventExtensions" :: .lp :: .word x :: .rp :: .comma :: ts => do
    guard (nameOK x)
    let (b,rest) ← flag ts
    return (.prevent x (.returned b),← finish rest)
  | .word "Object" :: .dot :: .word "isExtensible" :: .lp :: .word x :: .rp :: .comma :: ts => do
    guard (nameOK x)
    let (b,rest) ← flag ts
    return (.extensible x b,← finish rest)
  | .word "Reflect" :: .dot :: .word "hasOwnProperty" :: .lp :: .text k :: .rp :: .comma :: ts => do
    let (b,rest) ← flag ts
    return (.has k b,← finish rest)
  | .word "Reflect" :: .dot :: .word name :: .comma :: .word "undefined" :: ts => do
    let k := Assignments.ascii name
    guard (nameOK name && DescriptorScripts.ordinaryName k)
    return (.absent k,← finish ts)
  | _ => none

def throwing : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma ::
    .text k :: .comma :: .lc :: .rc :: .rp :: .semi :: ts => do
    guard (nameOK x)
    return (.defineFails x k,ts)
  | .word "Object" :: .dot :: .word "setPrototypeOf" :: .lp :: .word x :: .comma ::
    .word "Array" :: .dot :: .word "prototype" :: .rp :: .semi :: ts => do
    guard (nameOK x)
    return (.changeFails x,ts)
  | .word "Reflect" :: .dot :: .word "preventExtensions" :: .lp :: .word x :: .rp :: .semi :: ts => do
    guard (nameOK x)
    return (.prevent x .typeError,ts)
  | _ => none

def command : Reader Statement
  | .word "var" :: .word x :: .gt :: ts => do
    guard (nameOK x)
    declaration x ts
  | .word "Reflect" :: .dot :: .word "preventExtensions" :: .lp :: .word x :: .rp :: .semi :: ts => do
    guard (nameOK x)
    return (.prevent x .discard,ts)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (stmt,.rc :: .rp :: .semi :: rest) ← throwing ts | none
    return (stmt,rest)
  | _ => none

def reader : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← command ts
    return first :: (← reader n rest)

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (intact ts)
  reader ts.length (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Statement} (ok : parse ts = some p) :
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ReflectExtensible
