import Test262KeyIterationFields

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.KeyIteration
open BoundInvocation (Input Reader)
open FunctionGate (finalCall)

structure Request where
  method : API
  source : String
  result : String

def request : Reader Request
  | .word "var" :: .word out :: .eq :: .word "Object" :: .dot :: .word method ::
    .lp :: .word x :: .rp :: .semi :: rest => do
    let api ← match method with
      | "keys" => some API.keys
      | "getOwnPropertyNames" => some API.names
      | _ => none
    guard (BoundInvocation.identifier x)
    return (⟨api,x,out⟩,rest)
  | _ => none

def loopHead (owner : String) : Reader String
  | .word "for" :: .lp :: .word "var" :: .word x :: .word "in" ::
    .word holder :: .rp :: .lc :: rest => do
    guard (owner == holder)
    return (x,rest)
  | _ => none

def onlyOwn (owner key : String) : Input → Option Input
  | .word "if" :: .lp :: .word x :: .dot :: .word "hasOwnProperty" ::
    .lp :: .word y :: .rp :: .rp :: .lc :: rest => do
    guard (x == owner && y == key)
    return rest
  | _ => none

structure Copy where
  temp : String
  source : String
  index : String

def tempArray : Reader Copy
  | .word "var" :: .word tmp :: .eq :: .lb :: .rb :: .semi :: .word "for" ::
    .lp :: .word "var" :: .word k :: .word "in" :: .word x :: .rp :: .lc :: ts => do
    let .word holder :: .dot :: .word "push" :: .lp :: .word name :: .rp ::
      .semi :: .rc :: .rc :: tail ← onlyOwn x k ts | none
    guard (tmp == holder && k == name)
    return (⟨tmp,x,k⟩,tail)
  | _ => none

def copied (r : Request) (cp : Copy) (ts : Input) : Option (Goal × List String) := do
  guard (cp.source == r.source)
  let (index,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .lb ::
    .word y :: .rb :: .comma :: .word z :: .lb :: .word w :: .rb :: tail) ←
    loopHead r.result ts | none
  guard (x == cp.temp && y == index && z == r.result && w == index)
  let [.rc] ← finalCall tail | none
  return (.loop false .copied,[cp.temp,cp.index,index])

def first (r : Request) : Input → Option Goal
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x ::
    .dot :: .word "length" :: .comma :: .number n :: tail => do
    let .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word y :: .lb :: .number 0 :: .rb :: .comma :: .str s :: rest ← finalCall tail | none
    guard (r.result == x && x == y)
    let [] ← finalCall rest | none
    return (.first n s)
  | _ => none

def foundName : Reader (Option String)
  | .word "var" :: .word x :: .eq :: .word "false" :: .semi :: rest => some (some x,rest)
  | ts => some (none,ts)

def counter : Reader (Option (String × Nat))
  | .word "var" :: .word x :: .eq :: .number n :: .semi :: rest => some (some (x,n),rest)
  | ts => some (none,ts)

end JsProof.Test262.KeyIteration
