import Test262PrimitiveConstructRun

/-! Both positive and negative IsConstructor assertions are parsed.
The helper-only profile must start with its probe. The profile without
an extra include admits only direct new statements under assert.throws. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.PrimitiveConstruct.Parser
open PrimitiveHome
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open BigIntConversion.Parser (literal)

def family : String → Option Family
  | "BigInt" => some .bigInt
  | "Symbol" => some .symbol
  | _ => none

def parent : String → Option Parent
  | "Function" => some .function
  | "Object" => some .object
  | "BigInt" => some .bigInt
  | "Symbol" => some .symbol
  | _ => none

def flag : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def probe : Reader Statement
  | .word "assert" :: .lp :: .word "isConstructor" :: .lp :: .word name :: .rp :: xs =>
    do return (.probe (← family name) true,← close none xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "isConstructor" ::
    .lp :: .word name :: .rp :: .comma :: .word b :: xs =>
    do return (.probe (← family name) (← flag b),← close none xs)
  | _ => none

def prototype : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word name :: .rp ::
    .comma :: .word base :: .dot :: .word "prototype" :: xs =>
    do return (.prototype (← family name) (← parent base),← close none xs)
  | _ => none

def hook : Reader Argument
  | .lc :: .word name :: .lp :: .rp :: .lc :: xs => do
    let m ← BigIntMethod.Parser.method name
    let (raises,body) := match xs with
      | .word "throw" :: body => (true,body)
      | body => (false,body)
    let .word "new" :: .word "Test262Error" :: .lp :: .rp :: tail := body | none
    let .rc :: .rp :: rest ← blockEnd tail | none
    return (.hook m raises,rest)
  | _ => none

def argument : Reader Argument
  | .rp :: rest => some (.omitted,rest)
  | .word "BigInt" :: .lp :: xs => do
    let (d,.rp :: .rp :: rest) ← literal xs | none
    return (.nested d,rest)
  | .lc :: xs => hook (.lc :: xs)
  | xs => do
    let (d,.rp :: rest) ← literal xs | none
    return (.literal d,rest)

def body : Tokens → Option Tokens
  | .lp :: .rp :: .word "=>" :: .lc :: rest
  | .word "function" :: .lp :: .rp :: .lc :: rest => some rest
  | _ => none

def construct : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma :: xs => do
    let e ← BigIntWidth.Parser.fault {} name
    let .word "new" :: .word target :: .lp :: tail ← body xs | none
    let (arg,tail) ← argument tail
    let xs ← blockEnd tail
    return (.construct (← family target) arg e,← close none xs)
  | _ => none

def statements (enabled : Bool) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (first,tail) ← if enabled then prototype xs <|> construct xs else construct xs
    return first :: (← statements enabled n tail)

def read (enabled : Bool) (ts : Lex.Tokens) : Option Program := do
  let xs := ts.map (·.kind)
  let (head,tail) ← if enabled then probe xs else construct xs
  return head :: (← statements enabled tail.length tail)

end JsProof.Test262.PrimitiveConstruct.Parser
