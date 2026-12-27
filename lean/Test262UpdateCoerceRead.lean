import Test262Update

/-!
Closure bodies are return of a primitive, return of a fresh plain object
or throw of a string. A catch site either always fails or checks the
exact exception from coercion. No arbitrary JavaScript enters the profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)

abbrev Tokens := Update.Tokens
abbrev lexAll := Update.lexAll

inductive Body where
  | primitive (v : V)
  | allocate
  | raise (message : Text)
  deriving Repr, Lean.ToExpr

structure Shape where
  valueOf : Option Body
  toString : Option Body
  deriving Repr, Lean.ToExpr

inductive Check where
  | result (expression assigned : Update.Expected) (onError : Option Text)
  | message (expected : Text)
  | typeError
  deriving Repr, Lean.ToExpr

structure Trial where
  shape : Shape
  op : Operation
  capture : Bool
  check : Check
  deriving Repr, Lean.ToExpr

structure Program where
  trials : List Trial
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
open Update.Read (diagnostic direction expected)

def body (t : Tokens) : Option (Body × Tokens) := do
  let t ← take [.colon,.word "function",.lp,.rp,.lc] t
  let (result,t) ← if let some t := take [.word "return"] t then do
    sameLine t
    if let some t := take [.lc,.rc] t then pure (Body.allocate,t)
    else
      let (v,t) ← literal t
      pure (Body.primitive v,t)
  else do
    let t ← take [.word "throw"] t
    sameLine t
    let (.string s,t) ← stringKey t | none
    pure (Body.raise s,t)
  return (result,← take [.rc] ((take [.semi] t).getD t))

def shape (t : Tokens) : Option (Shape × Tokens) := do
  let t ← take [.word "var",.word "object",.eq,.lc] t
  let (methods,t) ← if let some t := take [.word "valueOf"] t then do
    let (v,t) ← body t
    if let some t := take [.comma,.word "toString"] t then
      let (s,t) ← body t
      pure (Shape.mk (some v) (some s),t)
    else pure (Shape.mk (some v) none,t)
  else do
    let (s,t) ← body (← take [.word "toString"] t)
    pure (Shape.mk none (some s),t)
  let endBody ← take [.rc] t
  if let some t := take [.semi] endBody then return (methods,t)
  let ⟨.word x,true⟩::_ := endBody | none
  guard (x == "var" || x == "if")
  return (methods,endBody)

def update (t : Tokens) : Option (Operation × Tokens) := do
  if let some (d,t) := direction t then
    return (⟨d,.before⟩,← take [.word "object"] t)
  let t ← take [.word "object"] t
  sameLine t
  let (d,t) ← direction t
  return (⟨d,.after⟩,t)

def catcher := take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp]

def normal (capture : Option Operation) (guardedTry : Bool) (t : Tokens) :
    Option (Operation × Check × Tokens) := do
  let t ← take [.word "if",.lp] t
  let (op,t) ← match capture with
    | some op => do pure (op,← take [.word "y"] t)
    | none => update t
  let (seen,t) ← expected (← take [.word "!=="] t)
  let t ← diagnostic (← take [.rp,.lc] t)
  let t ← take [.rc,.word "else",.lc,.word "if",.lp,.word "object",.word "!=="] t
  let (assigned,t) ← expected t
  let t ← diagnostic (← take [.rp,.lc] t)
  let t ← take [.rc,.rc] t
  if !guardedTry then return (op,.result seen assigned none,t)
  let (.string s,t) ← stringKey (← take [.word "e",.same] (← catcher t)) | none
  let t ← diagnostic (← take [.rp,.lc] t)
  let t ← diagnostic (← take [.rc,.word "else",.lc] t)
  return (op,.result seen assigned (some s),← take [.rc,.rc] t)

def abrupt (capture : Option Operation) (t : Tokens) : Option (Operation × Check × Tokens) := do
  let (op,t) ← match capture with
    | some op => pure (op,t)
    | none => do
      let (op,t) ← update t
      pure (op,← take [.semi] t)
  let t ← catcher (← diagnostic t)
  let (expect,t) ← if let some t := take [.word "e",.word "!=="] t then do
    let (.string s,t) ← stringKey t | none
    pure (Check.message s,t)
  else do
    let t ← take [.lp,.word "e",.word "instanceof",.word "TypeError",.rp,.word "!==",.word "true"] t
    pure (Check.typeError,t)
  let t ← diagnostic (← take [.rp,.lc] t)
  return (op,expect,← take [.rc,.rc] t)

def trial (t : Tokens) : Option (Trial × Tokens) := do
  let outer := take [.word "try",.lc] t
  let (methods,t) ← shape (outer.getD t)
  let (capture,t) ← if let some t := take [.word "var",.word "y",.eq] t then do
    let (op,t) ← update t
    pure (some op,← take [.semi] t)
  else pure (none,t)
  if let some (op,check,t) := normal capture outer.isSome t then
    return (⟨methods,op,capture.isSome,check⟩,t)
  guard outer.isSome
  let (op,check,t) ← abrupt capture t
  return (⟨methods,op,capture.isSome,check⟩,t)

def trials : Nat → Reader (List Trial)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    let (c,t) ← trial t
    let (more,t) ← trials fuel t
    return (c::more,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (c::cs,[]) ← Read.trials 24 ts | none
  return ⟨c::cs⟩
end JsProof.Test262.UpdateCoerce
