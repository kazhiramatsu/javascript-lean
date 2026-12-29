import Test262NumericInputCases

/-!
Use the certified decimal scanner, preserving zero sign, fractions, exponents, the global function name and whole argument expressions. The Power profile is selected from the parsed calls and cannot silently fall back to Direct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericInput
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals (Predicate Invoked V)
open JsProof.Objects.Conversion (valueOfKey toStringKey)

inductive Profile where
  | direct | helper | power
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | series (k : Predicate) (qs : List Probe)
  | loop
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.profile : Program → Profile
  | .loop => .helper
  | .series _ qs => if qs.any (fun q => q.arg.conditional) then .power else .direct

def lex := Lex.lexAll
namespace Read
abbrev Terms := List Lex.Kind
abbrev Parser (A : Type) := Terms → Option (A × Terms)

def unsigned (negative : Bool) : Parser Argument
  | .word "Infinity" :: ts =>
    some (.primitive (.number (signed negative .posInfinity)),ts)
  | .decimal n :: ts => do
    let x ← Decimal.ofRatio negative n 1
    return (.primitive (.number x),ts)
  | .fraction m e :: ts => do
    let x ← Decimal.ofParts negative m e
    return (.primitive (.number x),ts)
  | .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 :: .comma :: .decimal 53 :: .rp :: ts =>
      some (.power negative,ts)
  | _ => none

def argument : Parser Argument
  | .rp :: ts => some (.omitted,.rp::ts)
  | .lb :: .decimal 1 :: .rb :: ts => some (.array .one,ts)
  | .lb :: .word "Infinity" :: .rb :: ts => some (.array .infinity,ts)
  | .lb :: .word "NaN" :: .rb :: ts => some (.array .nan,ts)
  | .word "true" :: ts => some (.primitive (.flag true),ts)
  | .word "false" :: ts => some (.primitive (.flag false),ts)
  | .word "null" :: ts => some (.primitive .null,ts)
  | .word "undefined" :: ts => some (.primitive .undef,ts)
  | .word "NaN" :: ts => some (.primitive (.number .nan),ts)
  | .text s :: ts => some (.primitive (.text s),ts)
  | .sign true :: ts => unsigned true ts
  | ts => unsigned false ts

def value : Parser Bool
  | .word "true" :: ts => some (true,ts)
  | .word "false" :: ts => some (false,ts)
  | _ => none

def row (p : Predicate) : Parser Probe
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .lp :: ts => do
      guard (name = p.name)
      let (a,.rp::.comma::t) ← argument ts | none
      let (b,.comma::.text _::.rp::.semi::tail) ← value t | none
      return (⟨a,b⟩,tail)
  | _ => none

def rows (p : Predicate) : Nat → Terms → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
      let (x,t) ← row p ts
      let rest ← rows p n t
      return x::rest

def examples : Terms → Option Program
  | [.word "NaNs",.dot,.word "forEach",.lp,.word "function",.lp,.word "v",.comma,.word "i",.rp,.lc,
     .word "assert",.dot,.word "sameValue",.lp,.word "isNaN",.lp,.word "v",.rp,.comma,.word "true",
     .comma,.text s,.sign false,.word "i",.rp,.semi,.rc,.rp,.semi] => do
    guard (s = (bytes "value on position: ").map Char.toNat)
    return .loop
  | ts => do
    let _::_::_::_::.word f::_ := ts | none
    let p := if f = "isFinite" then Predicate.finite else .nan
    return .series p (← rows p ts.length ts)

end Read

def parse (ts : Lex.Tokens) : Option Program := Read.examples (ts.map Lex.Token.kind)

end JsProof.Test262.NumericInput
