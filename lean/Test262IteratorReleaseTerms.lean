import Test262IteratorReleaseClass

/-! Syntax of iterator method requests and assertion groups. A block
can bind at most one saved result. Reads require that exact binding
and a receiver distinct from every local or outer declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorRelease
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume bool)
open IteratorEager (assertion)
open PrototypeGlobals (finish)

def reading (it : String) (ts : Input) : Option (Reading × Input) := do
  let .word name :: .comma :: rest ← consume [.word it,.dot] (← assertion ts) | none
  guard (name == "closed" || name == "closeCount")
  let (d,t) ← scalar rest
  return (⟨name,d⟩,← finish t)

def before (it : String) : Reader (Option Reading)
  | .word "assert" :: .dot :: .word "sameValue" :: tail => do
    let (r,t) ← reading it (.word "assert" :: .dot :: .word "sameValue" :: tail)
    return (some r,t)
  | t => some (none,t)

def observedFields (x : String) (ts : Input) : Option (Event × Input) := do
  let .word b :: tail ← consume [.word x,.dot,.word "done",.comma] (← assertion ts) | none
  let tail ← assertion (← finish tail)
  let (v,t) ← scalar (← consume [.word x,.dot,.word "value",.comma] tail)
  return (.result ⟨← bool b,v⟩,← finish t)

structure Locals where
  it : Option String
  helper : String
  scope : List String
  saved : Option String := none

def request (s : Locals) (bindResult : Bool) (ts : Input) : Option (Event × Input) := do
  let scope : IteratorLive.Scope := ⟨s.it.getD "",s.helper,s.scope,[]⟩
  let ((q,d),.semi :: t) ← IteratorLive.invocation scope ts | none
  return (.request q d bindResult,t)

def observe (s : Locals) (ts : Input) : Option (Event × Input) := do
  if let some x := s.saved then
    if let some p := observedFields x ts then return p
  let some it := s.it | none
  let (r,t) ← reading it ts
  return (.field r,t)

def nextEvent (s : Locals) (ts : Input) : Option ((Event × Locals) × Input) := do
  match ts with
  | .word "assert" :: _ =>
    let (r,t) ← observe s ts
    return ((r,s),t)
  | .word "const" :: .word x :: .eq :: t
  | .word "let" :: .word x :: .eq :: t =>
    guard (s.saved.isNone && distinct (x::s.scope))
    let (r,u) ← request s true t
    return ((r,{s with saved := some x}),u)
  | _ =>
    let (r,t) ← request s false ts
    return ((r,s),t)

def events (s : Locals) : Nat → Reader (List Event)
  | _,.rc :: tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let ((e,s),t) ← nextEvent s ts
    let (es,tail) ← events s n t
    return (e::es,tail)

def requests (s : Locals) (pre : Option Reading) (ts : Input) : Option (Block × Input) := do
  let (es,tail) ← events s 12 ts
  guard (es.any (fun e => match e with | .request .. => true | _ => false))
  return (⟨pre,es⟩,tail)

end JsProof.Test262.IteratorRelease
