import Test262SuppressionLoop

/-! Closed proxy handlers and realm edits. Both return operands must occur on the same line as their keyword. An empty argument list and a list containing an empty array have different semantics. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression.Parse
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open ProtoRealm.Read (take)
open JsProof.Test262.Runtime (Lexeme)
open ProxyCall.Read (assertionEnd)
open ResourceInspect.Parse (same)

def proxy (arg : List Lexeme) (result : String) (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "new",.word "Proxy",.lp] ++ arg ++ [.comma,.lc,
    .word "get",.lp,.word "t",.comma,.word "p",.rp,.lc,.word "if",.lp,.word "p",
    .same,.str (ascii "prototype"),.rp,.lc,.word "return"]) ts
  let ⟨.word x,false⟩::t := t | none
  guard (x = result)
  let ⟨.word "t",false⟩::t ← take [.semi,.rc,.word "return"] t | none
  take [.lb,.word "p",.rb,.semi,.rc,.rc,.rp,.semi] t

def via (n : String) (one : Bool := false) : List Lexeme :=
  [.word "Reflect",.dot,.word "construct",.lp] ++ ctor ++ [.comma,.lb] ++
    (if one then [.lb,.rb] else []) ++ [.rb,.comma,.word n,.rp,.semi]

def compareParent (n : String) (rhs : List Lexeme) (ts : Tokens) : Option Tokens := do
  assertionEnd (← take (same ++ getProto ++ [.word n,.rp,.comma] ++ rhs) ts)

def custom (ts : Tokens) : Option (Nat × Nat) := do
  let ⟨.number a,_⟩::t ← take [.word "var",.word "custom",.eq,.lc,.word "x",.colon] ts | none
  let t ← take [.rc,.semi,.word "var",.word "newt",.eq] t
  let t ← proxy [.word "function",.lp,.rp,.lc,.rc] "custom" t
  let t ← take ([.word "var",.word "obj",.eq] ++ via "newt") t
  let t ← compareParent "obj" [.word "custom"] t
  let ⟨.number b,_⟩::t ← take (same ++ [.word "obj",.dot,.word "x",.comma]) t | none
  finish (← assertionEnd t)
  guard (a < 1000000 ∧ b < 1000000)
  return (a,b)

def item (ts : Tokens) : Option (Item × Tokens) := do
  if let some t := take proto ts then return (.prototype,t)
  let (x,t) ← simple ts
  return (.atom x,t)

def items : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← item ts
    let t ← take [.comma] t
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← items n t
    return (x::xs,t)

def loop (ts : Tokens) : Option (List Item) := do
  let (xs,t) ← items 16 (← take [.word "const",.word "values",.eq,.lb] ts)
  let t ← take [.word "const",.word "NewTarget",.eq,.word "new",.word "Function",.lp,.rp,.semi,
    .word "for",.lp,.word "const",.word "value",.word "of",.word "values",.rp,.lc,
    .word "const",.word "NewTargetProxy",.eq] t
  let t ← proxy [.word "NewTarget"] "value" t
  let t ← take ([.word "const",.word "error",.eq] ++ via "NewTargetProxy") t
  finish (← take [.rc] (← compareParent "error" proto t))
  return xs

def rhs (ts : Tokens) : Option (Message × Tokens) := do
  if let some t := take [.minus,.number 1] ts then
    return (.literal (.primitive (.number (.ofInt (-1)))),t)
  simple ts

def edits : Nat → Tokens → Option (List Message)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← rhs (← take [.word "newTarget",.dot,.word "prototype",.eq] ts)
    let t ← take ([.semi,.word "err",.eq] ++ via "newTarget" true) t
    let t ← compareParent "err" ([.word "other",.dot] ++ proto) t
    if t.isEmpty then return [v]
    return v :: (← edits n t)

def remote (ts : Tokens) : Option (List Message) := do
  let t ← take [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi,.word "var",.word "newTarget",.eq,.word "new",.word "other",
    .dot,.word "Function",.lp,.rp,.semi,.word "var",.word "err",.semi] ts
  edits 12 t

end JsProof.Test262.Suppression.Parse
