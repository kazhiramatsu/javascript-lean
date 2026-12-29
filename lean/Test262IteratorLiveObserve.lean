import Test262IteratorLiveTerms

/-! The Script can observe an object's result properties or bind
both fields with an object pattern. Results can only be reassigned
through mutable aliases. All assertions are consumed in order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorLive
open Values
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorEager (assertion)
open Objects.Iteration.Helper (Request)

structure Scope where
  source : String
  wrapper : String
  used : List String
  rewritable : List String := []

def request : String → Option Request
  | "next" => some .next
  | "return" => some .leave
  | _ => none

def invocation (scope : Scope) (ts : Input) : Option ((Request × Option Datum) × Input) := do
  let .word name :: .lp :: tail ← consume [.word scope.wrapper,.dot] ts | none
  let q ← request name
  if let .rp :: t := tail then return ((q,none),t)
  let (v,.rp :: t) ← scalar tail | none
  return ((q,some v),t)

def observations (s : Scope) (x : Option String) (ts : Input) :
    Option (Command × Input) := do
  let ((q,a),.semi :: t) ← invocation s ts | none
  let path := match x with
    | none => []
    | some n => [Runtime.Lexeme.word n,.dot]
  let .word b :: tail ← consume (path ++ [.word "done",.comma]) (← assertion t) | none
  let t ← assertion (← finish tail)
  let (v,t) ← scalar (← consume (path ++ [.word "value",.comma]) t)
  return (.request q a (.fields ⟨← bool b,v⟩),← finish t)

def declare (s : Scope) (canWrite : Bool) : Reader (Command × Scope)
  | .word x :: .eq :: ts => do
    guard (distinct (x :: s.used))
    let (cmd,t) ← observations s (some x) ts
    let allowed := if canWrite then x :: s.rewritable else s.rewritable
    return ((cmd,{s with used := x :: s.used,rewritable := allowed}),t)
  | .lc :: .word "done" :: .comma :: .word "value" :: .rc :: .eq :: ts => do
    let names := "done" :: "value" :: s.used
    guard (distinct names)
    let (cmd,t) ← observations s none ts
    return ((cmd,{s with used := names}),t)
  | _ => none

def mutate (s : Scope) (ts : Input) : Option (Command × Input) := do
  let .word name :: .eq :: tail ← consume [.word s.source,.dot] ts | none
  let q ← request name
  if let .word "null" :: .semi :: rest := tail then return (.replace q none,rest)
  let (b,.semi :: rest) ← arrow tail | none
  return (.replace q (some b),rest)

def test (s : Scope) (ts : Input) : Option (Command × Input) := do
  let t ← consume [.word s.source] (← assertion ts)
  match t with
  | .word "!==" :: .word w :: .comma :: .word b :: tail =>
    guard (s.wrapper == w)
    return (.distinct (← bool b),← finish tail)
  | .dot :: .word x :: .comma :: tail =>
    guard (x == "closed" || x == "v")
    let (d,t) ← scalar tail
    return (.read x d,← finish t)
  | _ => none

def expression (s : Scope) : Reader Command
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: .comma ::
      .lp :: .rp :: .arrow :: ts => do
    guard (err == "Error" || err == "TypeError")
    let ((q,a),tail) ← invocation s ts
    return (.request q a (.error err),← finish tail)
  | ts => do
    if let some p := test s ts then return p
    if let some p := mutate s ts then return p
    let ((q,a),.semi :: t) ← invocation s ts | none
    return (.request q a .ignored,t)

end JsProof.Test262.IteratorLive
