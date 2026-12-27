import Test262AsyncPromiseOrderReadBody

/-!
A source declaration sees only the preceding bindings. An immediate
constructor executor either performs a single exact resolution, performs
a single rejection, or has no code. The two array levels distinguish a
nested group inside a compound argument from a sibling source statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (Scope take variableId)
open AsyncPromiseIter (operation number)

def payload : Reader PromiseMethod.Expr := fun ts => do
  if let some t := take [.rp] ts then return (PromiseMethod.undefined,t)
  if let some t := take [.lc,.rc,.rp] ts then return (.newObject,t)
  let (v,ts) ← scalar ts
  return (.literal v,← take [.rp] ts)

def executor : Reader (List PromiseMethod.Call) := fun ts => do
  let ((xs,style),ts) ← closure ts
  if xs.isEmpty then
    let .block := style | none
    return ([],← take [.rc] ts)
  let reject := xs == ["_","reject"]
  guard (reject || xs == ["resolve"])
  let name := if reject then "reject" else "resolve"
  let (v,ts) ← payload (← take [.word name,.lp] ts)
  let body := [PromiseMethod.Call.invoke reject v]
  match style with
  | .block => return (body,← take [.semi,.rc] ts)
  | .expression => return (body,ts)

def readLeaf (s : Scope) : Reader Leaf := fun ts => do
  if let some rest := take [.word "new",.word "Promise",.lp] ts then
    let (calls,rest) ← executor rest
    return (.head (.construct calls),← take [.rp] rest)
  if let some rest := take [.word "Promise",.dot,.word "resolve",.lp] ts then
    let (v,rest) ← payload rest
    return (.head (.immediate false v),rest)
  if let some rest := take [.word "Promise",.dot,.word "reject",.lp] ts then
    let (v,rest) ← payload rest
    return (.head (.immediate true v),rest)
  if let some (v,rest) := scalar ts then return (.literal v,rest)
  let (name,rest) ← variableId ts
  guard (s.free name)
  return (.head (.existing name),rest)

def term (s : Scope) (arg : Reader α) : Reader (Term α) := fun ts => do
  if let some (op,rest) := (take [.word "Promise",.dot] ts >>= operation) then
    let (xs,rest) ← arrayBody arg 9 (← take [.lp,.lb] rest)
    let (items,rest) ← links s 7 (← take [.rp] rest)
    return (⟨.collect op xs,items⟩,rest)
  let (v,ts) ← readLeaf s ts
  let (items,ts) ← links s 7 ts
  if let .literal _ := v then guard items.isEmpty
  return (⟨.simple v,items⟩,ts)

def expression (s : Scope) : Reader Expression :=
  term s (term s (readLeaf s))

def originValue (x : Expression) : Bool :=
  match x.start with
  | .simple (.literal _) => false
  | _ => true

def declaration (s : Scope) : Reader (Scope × Statement) := fun ts => do
  if let some rest := take [.word "sequence",.eq,.lb] ts then
    guard (!s.sequence)
    let scope := {s with sequence := true}
    if let some t := take [.rb] rest then return ((scope,.init none),t)
    let (n,rest) ← number rest
    return ((scope,.init (some n)),← take [.rb] rest)
  let (name,ts) ← variableId ts
  guard (["a","b","c","p","p1","p2","p3"].contains name && !s.globals.contains name)
  let (x,ts) ← expression s (← take [.eq] ts)
  guard (originValue x)
  return (({s with globals := name::s.globals},.eval (some name) x),ts)

def declarations (s : Scope) : Nat → Reader (Scope × List Statement)
  | 0,_ => none
  | n+1,ts => do
    let ((next,stmt),ts) ← declaration s ts
    if let some rest := take [.semi] ts then return ((next,[stmt]),rest)
    let ((after,more),ts) ← declarations next n (← take [.comma] ts)
    return ((after,stmt::more),ts)

end JsProof.Test262.AsyncPromiseOrder
