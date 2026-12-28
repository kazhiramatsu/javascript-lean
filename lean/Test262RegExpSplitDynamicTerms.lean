import Test262RegExpSplitDynamicRun
import Test262RegExpSplitBorrowRead
import Test262RegExpClosureTerms

/-! Scopes distinguish ordinary mutable variables, named result records
and the two protected object bindings. Numeric valueOf expressions
are re-evaluated when the enclosing literal is evaluated. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSplitDynamic.Parser
open Objects (Key)
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)
open RegExpResult.Parser (members key)
open RegExpMatchError.Parser (raiseBody)
open RegExpProtocol.Parser (kind)
open RegExpClosures.Parser (raises)

structure Scope where
  used : List String := RegExpSplitBorrow.Parser.fixed
  variables : List String := []
  records : List String := []
  receiver : Option String := none
  splitter : Option String := none

def reply : Reader (Option Datum)
  | .word "return" :: xs => do
    let (d,tail) ← literal xs
    return (some d,← blockEnd tail)
  | ts => do return (none,← raises ts)

def expr (s : Scope) : Reader Expr
  | .lc :: .word "valueOf" :: .colon :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (x,.rc :: tail) ← reply xs | none
    return (.converting x,tail)
  | .word "Symbol" :: .dot :: .word sym :: xs => do
    return (.symbol (← kind sym),xs)
  | ts => do
    if let some (d,tail) := literal ts then return (.datum d,tail)
    let .word name :: xs := ts | none
    guard (s.variables.contains name)
    return (.variableName name,xs)

def member (s : Scope) : Reader (Key × Cell)
  | .word "get" :: xs => do
    let (k,tail) ← key xs
    return ((k,.poison),← raiseBody tail)
  | ts => do
    let (k,.colon :: xs) ← key ts | none
    let (e,tail) ← expr s xs
    return ((k,.data e),tail)

def record (s : Scope) := members (member s) [] 32

def array : Nat → Reader (List Datum)
  | _,.rb :: xs => some ([],xs)
  | k+1,ts => do
    let (d,tail) ← literal ts
    match tail with
    | .rb :: xs => return ([d],xs)
    | .comma :: xs =>
      let (ds,tail) ← array k xs
      return (d :: ds,tail)
    | _ => none
  | _,_ => none

def result (s : Scope) : Reader Exit
  | .lc :: xs => do
    let (fs,rest) ← record s xs
    return (.record fs,rest)
  | .lb :: xs => do
    let (ds,rest) ← array 32 xs
    return (.array ds,rest)
  | .word name :: xs => do
    if name = "null" then return (.value (.datum .null),xs)
    guard (s.records.contains name)
    return (.value (.variableName name),xs)
  | _ => none

end JsProof.Test262.RegExpSplitDynamic.Parser
