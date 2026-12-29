import Test262IteratorSurfaceRun

set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSurface
open BoundInvocation (Reader Input scalar)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def base : Reader Target
  | .word "this" :: ts => some (.global,ts)
  | .word "Iterator" :: .dot :: .word "from" :: ts => some (.member .fromFn,ts)
  | .word "Iterator" :: .dot :: .word "prototype" :: .dot :: .word m :: ts => do
    return (.member (.prototype (← IteratorPlan.Method.ofName m)),ts)
  | .word "Iterator" :: .dot :: .word "prototype" :: ts => some (.prototype,ts)
  | .word "Iterator" :: ts => some (.ctor,ts)
  | _ => none

def assertion := consume [.word "assert",.dot,.word "sameValue",.lp]

def expected : Reader (Option Values.Datum)
  | .word "Iterator" :: ts => some (none,ts)
  | ts => do
    let (v,tail) ← scalar ts
    return (some v,tail)

def claim (alias : String) (ts : Input) : Option (Claim × Input) := do
  let t ← assertion ts
  let (typeof,rest) := match t with
    | .word "typeof" :: xs => (true,xs)
    | xs => (false,xs)
  let .word name :: .dot :: .word field :: .comma :: after := rest | none
  guard (alias == name && ["writable","enumerable","configurable","value"].contains field)
  let (d,tail) ← expected after
  return (⟨field,typeof,d⟩,← finish tail)

def claims (alias : String) : Nat → Input → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← claim alias ts
    return c :: (← claims alias n t)

def reflect (pre : Before) : Input → Option Program
  | .word "const" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    let t ← consume [.word "Reflect",.dot,.word "getOwnPropertyDescriptor",.lp] ts
    let (target,.comma :: .str property :: .rp :: .semi :: rest) ← base t | none
    let c::cs ← claims name rest.length rest | none
    return .reflect pre target property (c :: cs)
  | _ => none

def preceding : Input → Option Program
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: ts => do
    let t ← consume [.lp,.word "Iterator",.rp,.comma,.word "Function",.dot,
      .word "prototype"] ts
    reflect .functionProto (← finish t)
  | ts => do
    let (t,.dot :: .word field :: .comma :: rest) ← base ts | none
    guard (field == "name" || field == "length")
    let (d,tail) ← expected rest
    reflect (.direct t ⟨field,false,d⟩) (← finish tail)

end JsProof.Test262.IteratorSurface
