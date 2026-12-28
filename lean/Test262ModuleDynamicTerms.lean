import Test262ModuleDynamicSyntax

/-!
Complete import expressions, a checked throwing ToString method
and the rejection observer. Bind occurrences to their actual declaration.
A line terminator after throw or before an arrow invalidates the syntax.
The optional declaration terminator is followed by a checked call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

namespace Read

open ModuleAsync.Read (take name sameLine)

abbrev Binding := Option (String × Text)

def coerce : Reader Binding
  | ⟨.word "const",_⟩ :: ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (Realm.available x)
    let ⟨.str thrown,false⟩ :: t ← take [.word "toString",.lp,.rp,.lc,.word "throw"] ts | none
    return (some (x,thrown),← take [.semi,.rc,.rc,.semi] t)
  | ts => some (none,ts)

/-- A phase-specific request reader plus the outer name that must remain visible. -/
structure Operand where
  outer : Option String
  read : Reader Argument

def distinct (obj : Operand) (x : String) := !obj.outer.any (· == x)

def request (obj : Binding) (ts : Tokens) : Option (Argument × Tokens) := do
  let ts ← take [.word "import",.lp] ts
  match obj, ts with
  | none, ⟨.str units,_⟩ :: ⟨.rp,_⟩ :: t =>
    let path ← Modules.Parse.ascii units
    let some .javascript := Modules.fileFormat path | none
    return (.string path,t)
  | some (key,reason), ⟨.word x,_⟩ :: ⟨.rp,_⟩ :: t =>
    guard (x == key)
    return (.object reason,t)
  | _,_ => none

def assertion (x : String) : Reader Assertion
  | ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ⟨.word y,_⟩ :: ts => do
    guard (x == y)
    match ts with
    | ⟨.dot,_⟩ :: ⟨.word "name",_⟩ :: ⟨.comma,_⟩ :: ⟨.str msg,_⟩ :: t =>
      return (.name (← Modules.Parse.ascii msg),t)
    | ⟨.comma,_⟩ :: ⟨.str msg,_⟩ :: t => return (.same msg,t)
    | _ => none
  | ⟨.word "notSameValue",_⟩ :: ts => do
    let ⟨.str msg,_⟩ :: t ← take [.lp,.word "typeof",.word x,.comma] ts | none
    guard ((← Modules.Parse.ascii msg) == "undefined")
    return (.defined,t)
  | _ => none

def handler (ts : Tokens) : Option (Assertion × Tokens) := do
  let (x,t) ← name (← take [.dot,.word "catch",.lp] ts)
  guard (sameLine t)
  let (a,t) ← assertion x (← take [.arrow,.lc,.word "assert",.dot] t)
  let t ← take [.rp,.semi,.rc,.rp,.dot,.word "then",.lp,
    .word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  return (a,t)

def chain (obj : Operand) (frame : Frame) (ts : Tokens) : Option (Program × Tokens) := do
  let (arg,t) ← obj.read ts
  let (a,t) ← handler t
  return (⟨frame,arg,a⟩,t)

def boolean : Reader Bool
  | ⟨.word "true",_⟩ :: t => some (true,t)
  | ⟨.word "false",_⟩ :: t => some (false,t)
  | _ => none

def returned : Reader Bool
  | ⟨.word "return",_⟩ :: t => do guard (sameLine t); return (true,t)
  | t => some (false,t)

def endDecl : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: rest => some rest
  | ts => do
    let ⟨.word _,true⟩ :: _ := ts | none
    return ts

def caller (f : String) (gen : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word f,.lp,.rp] ts
  if gen then take [.dot,.word "next",.lp,.rp] t else return t

def arrow (asyncCall : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.eq] ts
  let t ← if asyncCall then do
      let t ← take [.word "async"] t
      guard (sameLine t)
      pure t
    else pure t
  let ⟨.arrow,false⟩ :: rest ← take [.lp,.rp] t | none
  return rest

end Read

end JsProof.Test262.ModuleDynamic
