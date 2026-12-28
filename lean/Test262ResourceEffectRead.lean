import Test262ResourceEffectFunction
import ObjectArrayCreate

/-! Declarations, ordered registrations, indexed reads and source expectations. The optional message of a successful assertion must be a string literal. -/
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

def keys : Nat → Tokens → Option (List Key × Tokens)
  | 0,t => some ([],t)
  | n+1,t => do
    if let some t := take [.dot] t then
      let (s,t) ← word t
      guard (["length","disposed","disposeReadCount"].contains s)
      let (ks,t) ← keys n t
      return (key s::ks,t)
    if let ⟨.lb,_⟩ :: ⟨.number i,_⟩ :: ⟨.rb,_⟩ :: t := t then
      guard (i < 256)
      let (ks,t) ← keys n t
      return (Assign.indexKey i::ks,t)
    return ([],t)

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some (v,t) := constant ts then return (.constant v,t)
  let (x,t) ← name ts
  let (ks,t) ← keys 2 t
  return (.read x ks,t)

def list : Nat → Tokens → Option (List Source × Tokens)
  | n,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let n+1 := n | none
    let (x,t) ← source ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list n (← take [.comma] t)
    return (x::xs,t)

def compare (ts : Tokens) : Option (Op × Tokens) := do
  let (m,t) ← word (← take [.word "assert",.dot] ts)
  guard (m = "compareArray" ∨ m = "deepEqual")
  let (x,t) ← name (← take [.lp] t)
  let (xs,t) ← list t.length (← take [.comma,.lb] t)
  let t ← take [.rp] t
  -- One original compareArray call is terminated by the enclosing }.
  -- The caller checks that the entire remainder has been consumed.
  if t.isEmpty then return (.compare (m == "deepEqual") x xs,t)
  return (.compare (m == "deepEqual") x xs,← take [.semi] t)

def operation (x : String) (m : String) :=
  [Lexeme.word x,.dot,.word m,.lp,.rp]

def same (wait : Bool) (ts : Tokens) : Option (Op × Tokens) := do
  let t ← take ResourceConstruct.Parse.same ts
  if wait then
    if let some t := take [.word "await"] t then
      let (x,t) ← name t
      let t ← take [.dot,.word "disposeAsync",.lp,.rp,.comma,.word "undefined"] t
      return (.close x true,← assertionEnd t)
  let (a,t) ← source t
  let (b,t) ← source (← take [.comma] t)
  return (.same a b,← assertionEnd t)

def declaration (ts : Tokens) : Option (Decl × Tokens) := do
  if let some t := take [.word "new"] ts then
    let (x,t) ← word t
    let t ← take [.lp,.rp,.semi] t
    if x = "MyError" then return (.exception,t)
    return (.stack (← ResourceStack.familyOf x),t)
  if let some t := take [.lb,.rb,.semi] ts then return (.array,t)
  if let some t := take (operation "disposed" "slice" ++ [.semi]) ts then
    return (.snapshot,t)
  if let some (x,t) := name ts then
    if let some t := take [.dot,.word "move",.lp,.rp,.semi] t then return (.move x,t)
  if let some (v,t) := source ts then return (.cell v,← take [.semi] t)
  let (a,t) ← value ts
  return (.init a,← take [.semi] t)

def variableDef (ts : Tokens) : Option (Op × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  let (v,t) ← declaration (← take [.eq] t)
  return (.variableDef x v,t)

def functionDef (ts : Tokens) : Option (Op × Tokens) := do
  let (a,t) ← asyncPrefix ts
  let (x,t) ← name (← take [.word "function"] t)
  let (p,t) ← parameters t
  let (b,t) ← block false p t
  return (.functionDef x ⟨a,b⟩,t)

def registration (ts : Tokens) : Option (Op × Tokens) := do
  let (x,t) ← name ts
  let (m,t) ← word (← take [.dot] t)
  let t ← take [.lp] t
  if m = "move" then return (.move x,← take [.rp,.semi] t)
  guard (m = "use" ∨ m = "adopt" ∨ m = "defer")
  let (v,t) ← value t
  if m = "adopt" then
    let (f,t) ← value (← take [.comma] t)
    return (.add x m [v,f],← take [.rp,.semi] t)
  return (.add x m [v],← take [.rp,.semi] t)

def dispose (wait : Bool) (ts : Tokens) : Option (Op × Tokens) := do
  let t ← if wait then take [.word "await"] ts else some ts
  let (x,t) ← name t
  let m := if wait then "disposeAsync" else "dispose"
  return (.close x false,← take [.dot,.word m,.lp,.rp,.semi] t)

def both (ts : Tokens) : Option (Op × Tokens) := do
  let a := operation "stack" "disposeAsync" ++ [.semi]
  let t ← take ([.word "var",.word "p1",.eq] ++ a ++ [.word "var",.word "p2",.eq] ++ a ++
    [.word "await",.word "Promise",.dot,.word "all",.lp,.lb,.word "p1",.comma,.word "p2",
      .rb,.rp,.semi]) ts
  return (.both,t)

end Parse

end JsProof.Test262.ResourceEffect
