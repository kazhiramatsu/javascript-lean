import Test262FunctionNameEditsParse

/-! Queries, the global named declaration edit and all calls read from the entire token stream. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

open JsProof.Test262.Runtime (Tokens Lexeme)

def target : Tokens → Option (Target × Tokens)
  | ⟨.word "Object",_⟩::ts => some (.object,ts)
  | ⟨.word "function",_⟩::ts => do return (.plain,← take [.word "f",.lp,.rp,.lc,.rc] ts)
  | ⟨.word x,_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::⟨.dot,_⟩::⟨.word k,_⟩::ts =>
    match x,k with
    | "Function","apply" => some (.apply,ts)
    | "Function","call" => some (.call,ts)
    | "Array","forEach" => some (.forEach,ts)
    | "Array","some" => some (.someValue,ts)
    | _,_ => none
  | _ => none

def field : String → Option Field
  | "value" => some .value
  | "writable" => some .writable
  | "enumerable" => some .enumerable
  | "configurable" => some .configurable
  | _ => none

def expected : Tokens → Option (Expected × Tokens)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | ts => do
    let (b,t) ← boolean ts
    return (.boolean b,t)

def query (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take (checkPrefix ++ [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp]) ts
  let (x,t) ← target t
  let ⟨.word k,_⟩::⟨.comma,_⟩::t ← take [.comma,.str (ascii "name"),.rp,.dot] t | none
  let (e,t) ← expected t
  return (⟨x,← field k,e⟩,← take close t)

def queries : Nat → Tokens → Option (List Query × Tokens)
  | _,⟨.word "function",ln⟩::ts => some ([],⟨.word "function",ln⟩::ts)
  | n+1,ts => do
    let (q,t) ← query ts
    let (qs,t) ← queries n t
    return (q::qs,t)
  | _,_ => none

def rest : Nat → Tokens → Option (List Invocation)
  | _,[] => some []
  | n+1,⟨.word name,_⟩::⟨.lp,_⟩::ts => do
    guard (name == helperName true || name == helperName false)
    let (x,t) ← target ts
    return ⟨name == helperName true,x⟩::(← rest n (← take close t))
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let (loose,t) ← helper false ts
  let (strict,t) ← helper true t
  let (qs,t) ← queries 16 t
  let t ← take [.word "function",.word "f",.lp,.rp,.lc,.rc,.semi] t
  let (direct,t) ← replacement t
  let (.literal e,t) ← observes t | none
  let tests ← rest 12 t
  guard (!tests.isEmpty)
  return ⟨loose,strict,qs,direct,e,tests⟩

end JsProof.Test262.FunctionNameEdits
