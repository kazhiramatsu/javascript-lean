import Test262AnnexDateYearRun

/-! Read whole statements with fixed local roles. Literal diagnostic
messages have no effects. Every assertion and assignment is consumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateYear
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateFields (Term)
open DateRealm (Holds Created)
open Objects.Assign (bind_some_iff)
open ProtoRealm.Read (take Reader word)
open EnumerateOwnFlag (endAssert)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := DateUtc.lexAll

def constructorArgs : Reader (List Term) := fun ts => do
  let (xs,t) ← DateUtc.args 7 (← take [.word "new",.word "Date",.lp] ts)
  guard (!xs.isEmpty)
  return (xs,t)

def assertion : Reader Bool := fun ts => do
  let (name,t) ← word (← take [.word "assert",.dot] ts)
  guard (name == "sameValue" || name == "notSameValue")
  return (name == "sameValue",← take [.lp] t)

def compareNumber (same : Bool) : Reader Comparison := fun ts => do
  let (n,t) ← DateUtc.numeric (← take [.comma] ts)
  return (⟨n,same⟩,← endAssert t)

def argument : Reader Year := fun ts => do
  let t ← take [.word "date",.dot,.word "setYear",.lp] ts
  match t with
  | ⟨.rp,_⟩::rest => return (.omitted,rest)
  | ⟨.str s,_⟩::⟨.rp,_⟩::rest => return (.text s,rest)
  | _ =>
    let (n,tail) ← DateUtc.operand t
    return (.numeric n,← take [.rp] tail)

def getter : Reader Row := fun ts => do
  let (s,t) ← assertion ts
  let (xs,t) ← constructorArgs t
  let (k,t) ← compareNumber s (← take [.dot,.word "getYear",.lp,.rp] t)
  return (⟨xs,.get k⟩,t)

def stored (t : Tokens) := take [.word "date",.dot,.word "valueOf",.lp,.rp] t

def repeated : Reader Row := fun ts => do
  let (xs,t) ← constructorArgs (← take [.word "date",.eq] ts)
  let t ← take [.semi] t
  if let some (arg,u) := argument t then
    let (same,u) ← assertion (← take [.semi] u)
    let u ← take [.word "date",.dot,.word "getFullYear",.lp,.rp] u
    let (k,u) ← compareNumber same u
    return (⟨xs,.full arg k⟩,u)
  let (s,t) ← assertion t
  let (arg,t) ← argument t
  let (a,t) ← compareNumber s t
  let (s,t) ← assertion t
  let (b,t) ← compareNumber s (← stored t)
  return (⟨xs,.result arg a b⟩,t)

def prior : Reader Row := fun ts => do
  let (xs,t) ← constructorArgs ts
  let (ys,t) ← constructorArgs (← take [.semi,.word "var",.word "expected",.eq] t)
  let t ← take [.dot,.word "valueOf",.lp,.rp,.semi] t
  let (s,t) ← assertion t
  let (arg,t) ← argument t
  let t ← endAssert (← take [.comma,.word "expected"] t)
  let (s',t) ← assertion t
  let t ← endAssert (← take [.comma,.word "expected"] (← stored t))
  return (⟨xs,.saved ys arg s s'⟩,t)

def rows (p : Reader Row) : Nat → Tokens → Option Program
  | _, [] => some []
  | 0, _ => none
  | k+1, ts => do
    let (x,t) ← p ts
    return x::(← rows p k t)

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "var",.word "date",.eq] ts then
    let (x,[]) ← prior t | none
    return [x]
  let p ← match take [.word "var",.word "date",.semi] ts with
    | some t => rows repeated 12 t
    | none => rows getter 12 ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.AnnexDateYear
