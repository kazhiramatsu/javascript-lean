import Test262StringCodeHooksRun
import Test262StringCodeScan

/-! A declaration with no explicit semicolon is accepted only where
a line terminator separates the closing object brace from if. Omitted
semicolons at the end of method bodies are handled by blockEnd. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.StringCodeHooks.Parser
open TypedArrayBrands (Reader Tokens)
open StringCodeAlias (safe)

def kinds : Lex.Tokens → Tokens
  | [] => []
  | t::ts =>
    let splitAfter := match t.kind,ts with
      | .rc,n::_ => n.line && match n.kind with | .word "if" => true | _ => false
      | _,_ => false
    let tail := kinds ts
    t.kind :: (if splitAfter then .semi :: tail else tail)

def projection (name : String) : Reader Nat
  | .word "String"::.dot::.word "fromCharCode"::.lp::.word used::.rp::
      .dot::.word "charCodeAt"::.lp::.decimal i::.rp::t =>
    if name = used ∧ i ≤ 9007199254740991 then some (i,t) else none
  | _ => none

def comparison (guarded : Bool) (name : String) : Reader Action
  | .word "if"::.lp::t => do
    let (i,.word "!=="::t) ← projection name t | none
    let (d,.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::
      .text _::.sign false::.lp::t) ← BoxedMethod.Parser.literal t | none
    let (_,.rp::.rp::.semi::.rc::t) ← projection name t | none
    return (.compare guarded i d,t)
  | _ => none

def caught (name : String) : Reader String
  | .rc::.word "catch"::.lp::.word bound::.rp::.lc::.word "if"::.lp::t =>
    if safe bound && bound != name then some (bound,t) else none
  | _ => none

def failure (e : String) : Tokens → Option Tokens
  | .lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.sign false::
      .lp::.word used::.rp::.rp::.semi::.rc::.rc::t =>
    if e = used then some t else none
  | _ => none

def guardTail (name : String) (ts : Tokens) : Option Tokens := do
  let (e,.word used::.equal true false::.text _::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::.rp::.semi::.rc::.word "else"::t) ← caught name ts | none
  guard (e = used)
  failure e t

def handle (e : String) : Reader Caught
  | .word used::.word "!=="::.text s::.rp::t => do
    guard (e = used)
    return (.text s,← failure e t)
  | .lp::.word used::.word "instanceof"::.word "TypeError"::.rp::.word "!=="::.word "true"::.rp::t => do
    guard (e = used)
    return (.typeError,← failure e t)
  | _ => none

def shifting (name : String) : Reader Action
  | .word lhs::.word ">>>"::.decimal 0::.semi::.word "throw"::.word "new"::
      .word "Test262Error"::.lp::.text _::.sign false::.lp::.word again::.word ">>>"::
      .decimal 0::.rp::.rp::.semi::t => do
    guard (name = lhs ∧ name = again)
    let (e,t) ← caught name t
    let (want,t) ← handle e t
    return (.shift want,t)
  | _ => none

end JsProof.Test262.StringCodeHooks.Parser
