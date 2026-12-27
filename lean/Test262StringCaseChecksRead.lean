import Test262StringCaseCheckGuard

/-! One ordinary object literal per script. Fresh variable and catch
names are checked before either accepted template binds references.
The initial declaration can end at a line break after a closing
brace. No other unparsed statement may follow the checks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000

namespace JsProof.Test262.StringCaseChecks
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)

def wrapped (src : String) (init : StringScripts.Argument) : Tokens → Option Program
  | .word "var" :: .word lhs :: .gt :: .word "new" :: .word "String" :: .lp ::
    .word receiver :: .rp :: .dot :: .word method :: .lp :: .rp :: .semi ::
    .word "var" :: .word rhs :: .gt :: .text expected :: .semi :: xs => do
    guard (fresh [src] lhs && fresh [src,lhs] rhs)
    guard (receiver = src)
    let dir ← StringCase.Parser.direction method
    let xs ← projection lhs rhs "length" xs
    let xs ← projection lhs rhs "index" xs
    let xs ← projection lhs rhs "input" xs
    loopHead src lhs rhs xs
    return .loop ⟨src,init,dir,expected⟩
  | _ => none

def catching (src : String) (fields : StringCast.Fields) (method result : String) :
    Tokens → Option Program
  | .word "catch" :: .lp :: .word binder :: .rp :: .lc :: .word "if" :: .lp ::
    .word actual :: .equal true true :: .text expected :: .rp :: .lc :: xs => do
    guard (fresh [src,result] binder)
    guard (actual = binder)
    let [.rc] ← diagnostic [binder] xs | none
    return .handler ⟨src,fields,← StringCase.Parser.direction method,result,binder,expected⟩
  | _ => none

def trying (src : String) (fields : StringCast.Fields) : Tokens → Option Program
  | .word obj :: .dot :: .word target :: .gt :: .word "String" :: .dot ::
    .word "prototype" :: .dot :: .word method :: .semi :: .word "try" :: .lc ::
    .word "var" :: .word result :: .gt :: .word base :: .dot :: .word called ::
    .lp :: .rp :: .semi :: xs => do
    guard (fresh [src] result)
    guard (obj = src ∧ base = src ∧ target = method ∧ called = method)
    catching src fields method result (← diagnostic [] xs)
  | _ => none

def normal (src : String) (xs : Tokens) : Option Program := do
  let (.object fields,.semi :: tail) ← StringCalls.Parser.argument {} xs | none
  wrapped src (.object fields) tail

def abrupt (src : String) (xs : Tokens) : Option Program := do
  let (.object fields,tail) ← StringCast.Parser.initializer {} xs | none
  trying src fields tail

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word name :: .gt :: xs := StringCalls.Parser.kinds false ts | none
  guard (Realm.scriptIdentifier name)
  if let some p := Parser.normal name xs then return p
  Parser.abrupt name xs

end JsProof.Test262.StringCaseChecks
