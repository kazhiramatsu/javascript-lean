import Test262RegExpArrayRun

/-! Restricted operands for exec and test. The host global environment
is never queried for an arbitrary identifier. Only a trailing explicit
uninitialized var can introduce such an operand before its declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpOperand.Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)
open RegExpWord.Parser (fresh)

def declaration (ts : Tokens) : Option (Option String × Tokens) :=
  match ts.reverse with
  | .semi :: .word name :: .word "var" :: rev => do
    guard (fresh ["eval","arguments","undefined"] name)
    return (some name,rev.reverse)
  | _ => some (none,ts)

def immediate : Reader Operand
  | .rc :: .rp :: .lp :: .rp :: rest => some (.value (.immediate none),rest)
  | .word "return" :: ts => do
    let (d,tail) ← literal ts
    let .rp :: .lp :: .rp :: rest ← blockEnd tail | none
    return (.value (.immediate (some d)),rest)
  | _ => none

def input (name : Option String) : Reader Operand
  | .word "Math" :: .dot :: .word "NaN" :: xs => some (.absent,xs)
  | .lc :: .word "toString" :: .colon :: .word "function" :: .lp :: .rp ::
      .lc :: .word "return" :: .word "Math" :: .dot :: .word "PI" :: xs => do
    let .rc :: tail ← blockEnd xs | none
    return (.piMethod,tail)
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: xs => immediate xs
  | .word "new" :: .word "Boolean" :: .rp :: xs =>
    some (.value (.plain (.simple (.boxed (.datum (.flag false))))),.rp :: xs)
  | ts => do
    let (arg,tail) ← StringCalls.Parser.input {values := name.toList} ts
    return (.value arg,tail)

def params (name : Option String) : Reader Operand
  | .rp :: xs => some (.value (.plain (.simple (.atom (.datum .undef)))),xs)
  | ts => do
    let (v,.rp :: tail) ← input name ts | none
    return (v,tail)

def assign (r : String) : Tokens → Option Tokens
  | .word obj :: .dot :: .word "lastIndex" :: .gt :: tail => do
    guard (obj = r)
    return tail
  | _ => none

def setter (name : Option String) (r : String) (used : List String) : Reader Operand
  | .word "var" :: .word id :: .gt :: xs => do
    guard (fresh used id)
    let (v,.semi :: tail) ← input name xs | none
    let .word obj :: .semi :: rest ← assign r tail | none
    guard (id = obj)
    return (v,rest)
  | ts => do
    let (v,.semi :: rest) ← input name (← assign r ts) | none
    return (v,rest)

end JsProof.Test262.RegExpOperand.Parser
