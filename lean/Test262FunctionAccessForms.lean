import Test262FunctionAccessSyntax

/-!
Parse every assertion and both callback forms. Distinguish direct function accesses from an assignment to this inside a constructor. The bound-wrapper test requires the two ordered own checks and all four callbacks. No restricted return can cross a line boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open Objects (Object Heap ObjectId Descriptor Key)
open GeneratorMeta (V num flag key str fn link hidden)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (repack unpack)

open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii)
open Values (Text)
open AnnexEval (Reader message)
open AsyncFromSync (take start finish numberToken textToken)

def expression : List Lexeme := [.word "function",.lp,.rp,.lc,.rc]
def descriptor (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take ([.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ++
    expression ++ [.comma]) ts
  let (k,t) ← propertyName t
  pure (.inspect k .descriptor,← take [.rp,.semi] t)

def ownCheck : Reader Program := fun ts => do
  let t ← take ([.lp] ++ expression ++ [.rp,.dot,.word "hasOwnProperty",.lp]) ts
  let (k,t) ← propertyName t
  pure (.inspect k .own,← take [.rp,.semi] t)

def inCheck : Reader Program := fun ts => do
  let (k,t) ← propertyName ts
  pure (.inspect k .chain,← take ([.word "in"] ++ expression ++ [.semi]) t)

def inheritedDeclaration : Reader Program := fun ts => do
  let name := Origin.inherited.display
  let t ← take [.word "function",.word name,.lp,.rp,.lc,.rc] ts
  let ((k,q),t) ← access name (← thrown t)
  pure (.exercise .inherited k q,t)

def callback : Reader Program := fun ts => do
  let t ← take ([.word "var",.word "foo",.eq] ++ expression) (← thrown ts)
  let ((k,q),t) ← access "foo" (← finish t)
  pure (.exercise .callback k q,t)

def newReceiver : Reader Program := fun ts => do
  let (k,t) ← field (← take [.word "function",.lp,.rp,.lc,.word "this",.dot] ts)
  let (value,t) ← numberToken (← take [.eq] t)
  let t ← finish (← take [.semi,.rc] t)
  let t ← take [.word "var",.word "obj",.eq,.word "new",.word "foo",.lp,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "obj",.dot,.word k.text,.comma] t
  let (expected,t) ← numberToken t
  pure (.newReceiver k value expected,← take [.rp,.semi] (message t))

def hidden (k : Field) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "bound",.dot,
    .word "hasOwnProperty",.lp,.str (ascii k.text),.rp,.comma,.word "false"] ts
  take [.rp,.semi] (message t)

def pair (k : Field) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "bound",.dot,.word k.text,.semi,.rc,.rp,.semi] (← start "return" (← thrown ts))
  take [.word "bound",.dot,.word k.text,.eq,.lc,.rc,.semi,.rc,.rp,.semi] (← thrown t)

def bound : Reader Program := fun ts => do
  let t ← take [.word "function",.word "target",.lp,.rp,.lc,.rc,.word "var",.word "self",.eq,
    .lc,.rc,.semi,.word "var",.word "bound",.eq,.word "target",.dot,.word "bind",.lp,
    .word "self",.rp,.semi] ts
  let t ← hidden .arguments (← hidden .caller t)
  pure (.bind,← pair .arguments (← pair .caller t))

def statement : Reader Program := fun ts => do
  match ts with
  | ⟨.word "var",_⟩::_ =>
    let t ← take [.word "var",.word "foo",.eq] ts
    match t with
    | ⟨.word "function",_⟩::_ => newReceiver t
    | _ => constructorBody t
  | ⟨.word "function",_⟩::⟨.word "target",_⟩::_ => bound ts
  | ⟨.word "function",_⟩::⟨.word "foo",_⟩::_ => typedDeclaration ts
  | ⟨.word "function",_⟩::_ => inheritedDeclaration ts
  | ⟨.word "assert",_⟩::_ => callback ts
  | ⟨.word "Object",_⟩::_ => descriptor ts
  | ⟨.lp,_⟩::_ => ownCheck ts
  | _ => inCheck ts

end JsProof.Test262.FunctionAccess
