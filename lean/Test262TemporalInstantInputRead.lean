import Test262TemporalInstantInputNumeric

/-!
Tie every instanceof and epoch read to the same constant. A negative-zero expectation is refused because the millisecond getter has a positive zero. No access after an abrupt completion is admitted in the throwing arrow.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (Atom Reader take word arrow endTest)
open GeneratorMeta (V key)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def failure : Reader Row := fun ts => do
  let (kind,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let k ← match kind with
    | "RangeError" => some Fault.range
    | "TypeError" => some Fault.type
    | "SyntaxError" => some Fault.syntax
    | _ => none
  let t ← arrow (← take [.comma,.lp,.rp] t)
  let ((how,arg),t) ← call t
  return (⟨how,arg,.fails k⟩,← endTest t)

def milli : Reader Int := fun ts => do
  let (x,t) ← TemporalConstruct.literal ts
  let .integer n := x | none
  guard (n ≠ 0 ∨ (take [.minus] ts).isNone)
  return (n,t)

def tailNs : Reader Int := fun ts => do
  let t ← take [.dot,.word "epochNanoseconds",.comma] ts
  let (.big n,t) ← TemporalConstruct.literal t | none
  return (n,← endTest t)

def constant : Reader Row := fun ts => do
  let (x,t) ← word (← take [.word "const"] ts)
  guard (JsProof.Test262.Realm.available x)
  let ((how,a),t) ← call (← take [.eq] t)
  let t ← take [.semi] t
  let hit := take [.word "assert",.lp,.word x,.word "instanceof",.word "Temporal",.dot,.word "Instant"] t
  let u ← match hit with
    | some u => endTest u
    | none => some t
  let u ← take [.word x] (← same u)
  let (ms,u) ← (do
    let (m,v) ← milli (← take [.dot,.word "epochMilliseconds",.comma] u)
    return (some m,← take [.word x] (← same (← endTest v)))) <|> some (none,u)
  let (ns,u) ← tailNs u
  return (⟨how,a,.reads (some x) hit.isSome ms ns⟩,u)

def direct : Reader Row := fun ts => do
  let ((how,a),t) ← call (← same ts)
  let (ns,t) ← tailNs t
  return (⟨how,a,.reads none false none ns⟩,t)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (a,t) ← failure ts <|> constant ts <|> direct ts
    return a :: (← rows fuel t)

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  rows 64 ts

end JsProof.Test262.TemporalInstantInput
