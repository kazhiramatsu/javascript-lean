import Test262KeyIterationTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.KeyIteration
open BoundInvocation (Input Reader)
open FunctionGate (finalCall)

def closeBlock (guarded : Bool) : Input → Option Input
  | .rc :: rest => do
    if !guarded then return rest
    let .rc :: tail := rest | none
    return tail
  | _ => none

def avoid (x k : String) (guarded : Bool) : Input → Option Test
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp :: .word arr :: .lb ::
    .word i :: .rb :: .comma :: .str s :: rest => do
    guard (arr == x && i == k)
    let [] ← closeBlock guarded (← finalCall rest) | none
    return .avoid s
  | _ => none

def resultFlag (name : String) : Input → Option Bool
  | .word "assert" :: .lp :: .word x :: rest => do
    guard (name == x)
    let [] ← finalCall rest | none
    return true
  | .word "assert" :: .lp :: .bang :: .word x :: rest => do
    guard (name == x)
    let [] ← finalCall rest | none
    return false
  | _ => none

def find (x k name : String) (guarded : Bool) : Input → Option Test
  | .word "if" :: .lp :: .word arr :: .lb :: .word i :: .rb :: .same :: .str s ::
    .rp :: .lc :: .word result :: .eq :: .word "true" :: .semi ::
    .word "break" :: .semi :: .rc :: rest => do
    guard (arr == x && i == k && result == name)
    return .find s (← resultFlag name (← closeBlock guarded rest))
  | _ => none

def side (x k : String) : Reader Bool
  | .word arr :: .lb :: .word i :: .rb :: .comma :: ts => do
    guard (arr == x && i == k)
    return (false,ts)
  | .word i :: .comma :: ts => do
    guard (i == k)
    return (true,ts)
  | _ => none

def digits (x k name : String) (initial : Nat) (guarded : Bool) : Input → Option Test
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (index,.word holder :: .dot :: .word "toString" :: .lp :: .rp :: more) ← side x k ts | none
    let .word inc :: .increment :: .semi :: tail ← finalCall more | none
    guard (holder == name && inc == name)
    let [] ← closeBlock guarded tail | none
    return .decimal index initial
  | _ => none

def body (r : Request) (found : Option String) (ts : Input) : Option (Goal × List String) := do
  if found.isNone then
    if let some firstCase := first r ts then return (firstCase,[])
  let (count,xs) ← counter ts
  let (k,more) ← loopHead r.result xs
  let inner := onlyOwn r.result k more
  let guarded := inner.isSome
  let tail := inner.getD more
  match found,count with
  | some x,none => return (.loop guarded (← find r.result k x guarded tail),[k,x])
  | none,some (x,n) => return (.loop guarded (← digits r.result k x n guarded tail),[k,x])
  | none,none => return (.loop guarded (← avoid r.result k guarded tail),[k])
  | _,_ => none

end JsProof.Test262.KeyIteration
