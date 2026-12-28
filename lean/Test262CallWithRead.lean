import Test262CallWithTransfer

/-!
Closing the function before entering `with` and closing it inside create different terms. Preserve the order and nesting of both `try` and `with`, including each delete attempt and the zero controlling do-while.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionAlias.Read (textCheck numberCheck)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)
open Values (Text)


namespace Read

def a : Reader Nat := fun ts => do
  numberToken (← take [.word "var",.word "a",.eq] ts)

def obj : Reader Nat := fun ts => do
  numberToken (← take [.word "var",.word "__obj",.eq,.lc,.word "a",.colon] ts)

def base : Reader Nat := fun ts => do
  let (n,ts) ← obj ts
  pure (n,← take [.rc,.semi] ts)

def bindClosure (name : String) (ts : Tokens) : Option Tokens := do
  finish (← closure name (← take [.word "var",.word "__func",.eq] ts))

def call : L := [.word "__func",.lp,.rp]
def assignCall : L := [.word "result",.eq] ++ call ++ [.semi]

def dropVar : L := [.word "delete",.word "__obj",.semi]

def placement (inside : Bool) : Reader Program := fun ts => do
  let (x,ts) ← a ts
  let ts ← take [.semi] ts
  let ts ← if inside then pure ts else bindClosure "a" ts
  let (y,ts) ← base ts
  let ts ← take withObject ts
  let ts ← if inside then do
      let ts ← closure "a" (← take [.word "result",.eq,.lp] ts)
      take [.rp,.lp,.rp,.semi] ts
    else take assignCall ts
  let (expected,ts) ← numberCheck [.word "result"] (← take [.rc] ts)
  pure (.placement inside x y expected,ts)

def caught (inner nested : Bool) : Reader Program := fun ts => do
  guard (!(inner && nested))
  let (x,ts) ← a ts
  let (y,ts) ← obj (← take [.semi] ts)
  let (z,ts) ← if nested then do
      let (z,ts) ← numberToken (← take [.comma,.word "__obj",.colon,.lc,.word "a",.colon] ts)
      pure (some z,← take [.rc] ts)
    else pure (none,ts)
  let start : L := [.word "try",.lc]
  let outer := if inner then withObject ++ start else start ++ withObject
  let ts ← take ([.rc,.semi] ++ outer ++ (if nested then withObject else [])) ts
  let (tag,ts) ← numberToken (← thrown (← bindClosure "a" ts))
  let endTry : L := if inner then [.rc] else if nested then [.rc,.rc,.rc] else [.rc,.rc]
  let ts ← take ([.semi] ++ endTry ++ catcher ++ [.semi,.rc]) ts
  let ts ← if inner then take (.rc :: dropVar) ts else pure ts
  let (expected,ts) ← numberCheck [.word "result"] (← take assignCall ts)
  pure (.caught inner x y z tag expected,ts)

def replace : Reader Program := fun ts => do
  let (x,ts) ← a ts
  let (y,ts) ← base (← take [.semi] ts)
  let ts ← bindClosure "a" (← take (withObject ++ [.word "do",.lc]) ts)
  let (z,ts) ← base (← take ([.rc,.word "while",.lp,.number 0,.rp,.semi,.rc] ++ dropVar) ts)
  let ts ← take (withObject ++ assignCall ++ [.rc]) ts
  let (expected,ts) ← numberCheck [.word "result"] ts
  pure (.replace x y z expected,ts)

end Read

end JsProof.Test262.CallWith
