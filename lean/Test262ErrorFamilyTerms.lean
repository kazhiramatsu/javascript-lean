import Test262ErrorFamilySyntax

/-!
The parser keeps new, call and value lookup distinct. A bare new F has
no following selector here because new F.x parses as new (F.x).
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open GeneratorMeta (Reader)
open GeneratorMeta.Read (take name word datum boolean finish label)

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,tail) ← name ts
  guard ((Family.read x).isNone && x != "Function")
  return (x,tail)

def reference (ts : Tokens) : Option (String × Tokens) := do
  let (x,tail) ← word ts
  if (Family.read x).isSome || x == "Function" then return (x,tail)
  binding ts

def string : Reader Text
  | ⟨.str s,_⟩ :: ts => some (s,ts)
  | _ => none

def message : Reader Message
  | ⟨.rp,_⟩ :: ts => some (.absent,ts)
  | ⟨.word "undefined",_⟩ :: ⟨.rp,_⟩ :: ts => some (.undef,ts)
  | ⟨.str t,_⟩ :: ⟨.rp,_⟩ :: ts => some (.given t,ts)
  | _ => none

def fields : Nat → Term → Tokens → Option (Term × Tokens)
  | 0,_,_ => none
  | n+1,e,ts => do
    if let some (x,tail) := (take [.dot] ts).bind word then
      if x == "prototype" || x == "constructor" || x == "length" ||
          x == "name" || x == "message" then
        return ← fields n (.field e x) tail
    return (e,ts)

def referenceTerm (ts : Tokens) : Option (Term × Tokens) := do
  let start := take [.word "new"] ts
  let (x,tail) ← reference (start.getD ts)
  if let some rest := take [.lp] tail then
    let (m,rest) ← message rest
    return ← fields 9 (.make start.isSome x m) rest
  if start.isSome then
    guard (take [.dot] tail).isNone
    return (.make true x .absent,tail)
  fields 9 (.ref x) tail

def inspection (ts : Tokens) : Option (Test × Tokens) := do
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    return (.parent,t)
  if let some t := take [.word "isConstructor",.lp] ts then return (.ctor,t)
  let t ← take [.word "Object",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp] ts
  return (.tag,t)

def term : Nat → Reader Term
  | 0,_ => none
  | n+1,ts => do
    if let some tail := take [.word "typeof"] ts then
      let (arg,tail) ← term n tail
      return (.inspect .kind arg,tail)
    if let some tail := take [.bang] ts then
      let (arg,tail) ← term n tail
      return (.inspect .negate arg,tail)
    if let some (test,tail) := inspection ts then
      let (arg,tail) ← term n tail
      return (.inspect test arg,← take [.rp] tail)
    if let some (d,rest) := datum ts then return (.datum d,rest)
    let (e,tail) ← referenceTerm ts
    if let some rest := take [.dot,.word "hasOwnProperty",.lp] tail then
      let (s,rest) ← string rest
      return (.owns e s,← take [.rp] rest)
    if let some rest := take [.dot,.word "isPrototypeOf",.lp] tail then
      let (v,rest) ← term n rest
      return (.ancestor e v,← take [.rp] rest)
    return (e,tail)

def expected (ts : Tokens) : Option (Term × Tokens) := do
  if let some (d,rest) := datum ts then return (.datum d,rest)
  let (x,tail) ← word ts
  guard (Family.read x).isSome
  return (.ref x,tail)

def flagField (x : String) (ts : Tokens) : Option (Bool × Tokens) := do
  boolean (← take [.word x,.colon] ts)

def value (ts : Tokens) : Option (Term × Tokens) := do
  expected (← take [.word "value",.colon] ts)

def endLiteral (ts : Tokens) : Option Tokens :=
  take [.rc] ((take [.comma] ts).getD ts)

-- Two data literal layouts. Duplicate or extra properties cannot be skipped.
def descriptor (ts : Tokens) : Option (Expect × Tokens) := do
  let ts ← take [.lc] ts
  if let some (e,tail) := flagField "enumerable" ts then
    let (w,tail) ← flagField "writable" (← take [.comma] tail)
    let (c,tail) ← flagField "configurable" (← take [.comma] tail)
    let (v,tail) ← value (← take [.comma] tail)
    return (⟨some v,w,e,c⟩,← endLiteral tail)
  let first := value ts
  let rest ← match first with
    | none => some ts
    | some (_,tail) => take [.comma] tail
  let (w,rest) ← flagField "writable" rest
  let (e,rest) ← flagField "enumerable" (← take [.comma] rest)
  let (c,rest) ← flagField "configurable" (← take [.comma] rest)
  return (⟨first.map Prod.fst,w,e,c⟩,← endLiteral rest)

end Read
end JsProof.Test262.ErrorFamily
