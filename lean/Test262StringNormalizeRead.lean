import Test262StringNormalizeSteps
import Test262StringInputs
import Test262StringLiteralScan

/-! Only direct calls on literal strings or earlier bindings. Forms
admit single-element arrays and ordinary toString methods returning
literal strings. No free variables are accepted in a method body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringNormalize
abbrev lexAll := StringLiteralScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts (Argument)
open StringScripts.Parser (Scope)
open BigIntMethod.Parser (blockEnd close)

def subject (env : Scope) : Reader Argument
  | .text t :: xs => some (.simple (.atom (.datum (.text t))),xs)
  | .word name :: xs => do
    guard (env.values.contains name)
    return (.name name,xs)
  | _ => none

def input (env : Scope) : Reader Argument
  | .word "undefined" :: xs => some (.simple (.atom (.datum .undef)),xs)
  | .lb :: .text s :: .rb :: xs => some (.simple (.array (some (.text s))),xs)
  | .word "new" :: .word "String" :: .lp :: .text s :: .rp :: xs =>
    some (.simple (.boxed (.datum (.text s))),xs)
  | .lc :: .word "toString" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "return" :: .text s :: xs => do
    let .rc :: rest ← blockEnd xs | none
    return (.object [(Objects.Conversion.toStringKey,
      .method ⟨none,.give (.atom (.datum (.text s)))⟩)],rest)
  | xs => subject env xs

def params (env : Scope) : Reader (List Argument)
  | .rp :: xs => some ([],xs)
  | xs => do
    let (v,.rp :: tail) ← input env xs | none
    return ([v],tail)

def statement (env : Scope) : Reader (Scope × Statement)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (env.safe name)
    let (v,.semi :: rest) ← input env xs | none
    return ((env.bind name false,.bind true name v),rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (r,.dot :: .word "normalize" :: .lp :: tail) ← subject env xs | none
    let (vs,.comma :: next) ← params env tail | none
    let (want,last) ← subject env next
    return ((env,.verify ⟨r,vs,want⟩),← close none last)
  | .word name :: .gt :: xs => do
    guard (env.values.contains name)
    let (v,.semi :: rest) ← input env xs | none
    return ((env,.bind false name v),rest)
  | _ => none

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,s),tail) ← statement env xs
    return s :: (← statements n next tail)

end Parser

def parse (ts : Lex.Tokens) := Parser.statements ts.length {} (ts.map (·.kind))

end JsProof.Test262.StringNormalize
