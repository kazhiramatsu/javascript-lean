import Test262AggregateTargetRun
import Test262GlobalPrimitiveRead

/-!
Require the exact NewTarget object and references. Both Return statements in the handler must be on the same line as their expressions. The only dynamic code is Function() with an empty argument list. Parse numeric and text inputs independently from checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateTarget
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension)
open ErrorIdentity (Target prototypeKey place seed Ready)
open AggregateFields (Store V p ctor empty)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (string numberLit)

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match Runtime.Lex.scan false (input.length+1) false input with
  | none => reject "aggregate-target" "unsupported token"
  | some ts => .ok ts

def proto := [Lexeme.word "AggregateError",.dot,.word "prototype"]
def same := [Lexeme.word "assert",.dot,.word "sameValue",.lp]
def parentCheck (name : String) (expected : List Lexeme) :=
  same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word name,.rp,.comma] ++ expected ++ [.rp,.semi]

def proxy := [Lexeme.eq,.word "new",.word "Proxy",.lp]
def body (id : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word name,false⟩::a ← take [.comma,.lc,.word "get",.lp,.word "t",.comma,.word "p",.rp,.lc,
    .word "if",.lp,.word "p",.same,.str (ascii "prototype"),.rp,.lc,.word "return"] ts | none
  guard (name = id)
  let ⟨.word "t",false⟩::b ← take [.semi,.rc,.word "return"] a | none
  take [.lb,.word "p",.rb,.semi,.rc,.rc,.rp,.semi] b

def constructCall (who : String) : List Lexeme :=
  [.eq,.word "Reflect",.dot,.word "construct",.lp,.word "AggregateError",.comma,.lb,.lb,.rb,
    .rb,.comma,.word who,.rp,.semi]

def customBody (ts : Tokens) : Option Program := do
  let (n,a) ← numberLit (← take [.eq,.lc,.word "x",.colon] ts)
  let b ← take ([.rc,.semi,.word "var",.word "newt"] ++ proxy ++
    [.word "function",.lp,.rp,.lc,.rc]) a
  let c ← body "custom" b
  let (e,d) ← numberLit (← take ([.word "var",.word "obj"] ++ constructCall "newt" ++
    parentCheck "obj" [.word "custom"] ++ same ++ [.word "obj",.dot,.word "x",.comma]) c)
  let [] ← take [.rp,.semi] d | none
  return .customValue n e

def loopBody (ts : Tokens) : Option Program := do
  let (n,a) ← numberLit (← take [.word "const",.word "values",.eq,.lb,.word "undefined",
    .comma,.word "null",.comma] ts)
  let (s,b) ← string (← take [.comma,.word "false",.comma,.word "true",.comma,.word "Symbol",
    .lp,.rp,.comma] a)
  let c ← take ([.comma] ++ proto ++ [.comma,.rb,.semi,.word "const",.word "NewTarget",.eq,
    .word "new",.word "Function",.lp,.rp,.semi,.word "for",.lp,.word "const",.word "value",
    .word "of",.word "values",.rp,.lc,.word "const",.word "NewTargetProxy"] ++
    proxy ++ [.word "NewTarget"]) b
  let d ← body "value" c
  let [] ← take ([.word "const",.word "error"] ++ constructCall "NewTargetProxy" ++
    parentCheck "error" proto ++ [.rc]) d | none
  return .fallback n s

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "var",_⟩::⟨.word "obj",_⟩::⟨.eq,_⟩::more =>
    match more with
    | ⟨.word "new",_⟩::u =>
      let [] ← take ([.word "AggregateError",.lp,.lb,.rb,.rp,.semi] ++ parentCheck "obj" proto) u | none
      return .standard
    | _ =>
      let (s,t) ← string (← take [.word "AggregateError",.lp,.lb,.rb,.comma] more)
      let [] ← take ([.rp,.semi] ++ parentCheck "obj" proto ++
        [.word "assert",.lp,.word "obj",.word "instanceof",.word "AggregateError",.rp,.semi]) t | none
      return .call s
  | ⟨.word "var",_⟩::⟨.word "custom",_⟩::u => customBody u
  | _ => loopBody ts

end JsProof.Test262.AggregateTarget
