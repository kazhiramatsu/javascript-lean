import Test262JSONArrayExitRun

/-! The observations use disjoint declarations. No statement can
observe any object or binding from a previous assertion. The two
parameters of the trap are checked against the captured coercer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.JSONArrayExit
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONGetter (raiseBody)
open JSONWrapper (close)
open GeneratorMeta (ascii)

abbrev lexAll := JSONReviver.lexAll

def captured : Reader (Option String)
  | .word "var" :: .word name :: .eq :: .lc :: .word "valueOf" :: ts => do
    let ts ← raiseBody (← consume [.colon,.word "function",.lp,.rp] ts)
    let .semi :: ts ← close ts | none
    return (some name,ts)
  | ts => some (none,ts)

def build (name : String) (coercer : Option String) : Reader Site
  | .word "Proxy" :: ts => do
    let ts ← consume [.lp,.lb,.rb,.comma,.lc,.word "get",.colon,.word "function",.lp] ts
    let (trap,ts) ← JSONTrap.getBody coercer ts
    let .rp :: .semi :: ts ← close ts | none
    match trap with
    | .length => return (.length,ts)
    | .valueOf => return (.conversion,ts)
    | _ => none
  | .word "Array" :: .lp :: .number n :: .rp :: .semi :: ts => do
    guard coercer.isNone
    let .str k :: ts ← consume [.word "Object",.dot,.word "defineProperty",.lp,.word name,
      .comma] ts | none
    let ts ← raiseBody (← consume [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp] ts)
    let .rp :: .semi :: ts ← close ts | none
    return (.index n k,ts)
  | _ => none

def locationOf (name : String) : Reader Position
  | .word "null" :: .comma :: .word x :: ts =>
    if x == name then some (.forNull,ts) else none
  | .lc :: .rc :: .comma :: .word x :: ts =>
    if x == name then some (.forObject,ts) else none
  | .lb :: .rb :: .comma :: .word x :: ts =>
    if x == name then some (.forArray,ts) else none
  | .lb :: .word x :: .rb :: ts =>
    if x == name then some (.nested,ts) else none
  | .lc :: ts => do
    let (k,.colon :: .word x :: .rc :: ts) ← JSONStringify.label ts | none
    guard (x == name && k != ascii "__proto__")
    return (.field k,ts)
  | .word x :: ts => if x == name then some (.direct,ts) else none
  | _ => none

def statements : Nat → List String → Input → Option Program
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,names,ts => do
    let (coercer,.word "var" :: .word name :: .eq :: .word "new" :: ts) ← captured ts | none
    let names := name :: coercer.toList ++ names
    guard (BoundInvocation.distinct names)
    let (site,ts) ← build name coercer ts
    let .word error :: ts ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
    let want ← match error with
      | "Test262Error" => some JSONTrap.Expected.user
      | "TypeError" => some JSONTrap.Expected.typeError
      | _ => none
    let ts ← consume [.comma,.word "function",.lp,.rp,.lc,.word "JSON",.dot,.word "stringify",.lp] ts
    let (path,.rp :: .semi :: .rc :: ts) ← locationOf name ts | none
    return ⟨site,path,want⟩::(← statements n names (← finish ts))

def parse (tokens : Runtime.Tokens) : Option Program := do
  let p ← statements 33 [] (← JSONReviver.separated tokens)
  guard (!p.isEmpty)
  return p

end JsProof.Test262.JSONArrayExit
