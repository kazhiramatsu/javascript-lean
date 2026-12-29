import Test262ReflectConstructRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectConstruct
open DescriptorScripts.Parser (Tokens Reader)
open ReflectAbrupt (localName intact lexAll)

def command : Reader Code
  | .word "var" :: .word x :: .gt :: .lc :: .rc :: .semi :: ts => do
    guard (localName x)
    return (.ordinary x,ts)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma ::
    .text key :: .comma :: .lc :: .word "get" :: .colon :: ts => do
    guard (localName x && key == Assignments.ascii "length")
    let .rc :: .rp :: .semi :: rest ← ReflectAbrupt.throwing ts | none
    return (.getter x,rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: .word "Reflect" :: .dot :: .word "construct" ::
    .lp :: ts => do
    let (vs,.semi :: .rc :: .rp :: .semi :: rest) ← ReflectAbrupt.operands ts.length ts | none
    guard (vs.length == 2 || vs.length == 3)
    return (.check (← ReflectAbrupt.expected error) vs,rest)
  | _ => none

def commands : Nat → Tokens → Option (List Code)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← command ts
    return first :: (← commands n rest)

def reader : Tokens → Option (List Code)
  | .word "function" :: .word x :: .lp :: .rp :: .lc :: .rc :: ts => do
    guard (localName x)
    return .functionDecl x :: (← commands ts.length ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option (List Code) := do
  guard (intact ts)
  reader (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Code} (ok : parse ts = some p) :
    intact ts = true ∧ reader (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ReflectConstruct
