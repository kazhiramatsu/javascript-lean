import Test262ResourceEffectRead

/-! The try statement and the three deep identity checks have distinct normal and exceptional exits. A normal exit cannot pass an unconditional assertion failure. All accepted bodies end at the closing token of the Script or helper. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

namespace Parse
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)
open ProxyOrigin.Read (sameLine)
open ProxyCall.Read (assertionEnd)

def errorClass (ts : Tokens) : Option (Op × Tokens) := do
  return (.errorClass,← take [.word "class",.word "MyError",.word "extends",.word "Error",.lc,.rc] ts)

def error (wait : Bool) (ts : Tokens) : Option (Op × Tokens) := do
  let t ← if wait then take [.word "await",.word "assert",.dot,.word "throwsAsync",.lp,
      .word "MyError",.comma,.word "async"] ts
    else take [.word "assert",.dot,.word "throws",.lp,.word "MyError",.comma] ts
  if wait then sameLine t
  let t ← take [.word "function",.lp,.rp,.lc] t
  let (.close "stack" false,t) ← dispose wait t | none
  return (.expectError,← assertionEnd (← take [.rc] t))

def wrapper (wait : Bool) (path : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← if wait then
    take (ResourceConstruct.Parse.same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp] ++ path ++
      [.rp,.comma,.word "SuppressedError",.dot,.word "prototype"]) ts
  else take ([.word "assert",.lp] ++ path ++ [.word "instanceof",.word "SuppressedError"]) ts
  assertionEnd t

def identity (path : List Lexeme) (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take (ResourceConstruct.Parse.same ++ path ++ [.comma]) ts)
  return (x,← assertionEnd t)

def suppressed (wait : Bool) (ts : Tokens) : Option (Op × Tokens) := do
  let t ← if wait then
    take ([.word "var",.word "promise",.eq] ++ operation "stack" "disposeAsync" ++
      [.semi,.word "try",.lc,.word "await",.word "promise",.semi]) ts
  else take ([.word "try",.lc] ++ operation "stack" "dispose" ++ [.semi]) ts
  let t ← assertionEnd (← take [.word "assert",.lp,.word "false"] t)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] t
  let x := [Lexeme.word "e"]
  let y := x ++ [.dot,.word "suppressed"]
  let (a,t) ← identity (x ++ [.dot,.word "error"]) (← wrapper wait x t)
  let (b,t) ← identity (y ++ [.dot,.word "error"]) (← wrapper wait y t)
  let (c,t) ← identity (y ++ [.dot,.word "suppressed"]) t
  return (.suppressed a b c,← take [.rc] t)

def op (wait : Bool) (ts : Tokens) : Option (Op × Tokens) :=
  variableDef ts <|> functionDef ts <|> registration ts <|> dispose wait ts <|> same wait ts <|>
  compare ts <|> (if wait then both ts else none) <|> errorClass ts <|> error wait ts <|>
  suppressed wait ts

def ops (wait : Bool) : Nat → Tokens → Option (List Op)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (o,t) ← op wait t
    return o :: (← ops wait n t)

def wrap (ts : Tokens) : Option (Bool × Tokens) := do
  let some t := ResourceTurn.Parse.wrapper ts | return (false,ts)
  let t ← take [.semi,.rp,.rc] t.reverse
  return (true,t.reverse)

end Parse

def parse (ts : Tokens) : Option Program := do
  let (wait,t) ← Parse.wrap ts
  let xs ← Parse.ops wait t.length t
  let k ← xs.findSome? fun o => match o with | .variableDef _ (.stack k) => some k | _ => none
  let p : Program := ⟨k,wait,xs⟩
  guard p.valid
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    ∃ body, Parse.wrap ts = some (p.awaited,body) ∧
      Parse.ops p.awaited body.length body = some p.ops ∧ p.valid = true := by
  obtain ⟨⟨wait,t⟩,wrap,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ops,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨k,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨t,wrap,got,gate.mp valid⟩

end JsProof.Test262.ResourceEffect
